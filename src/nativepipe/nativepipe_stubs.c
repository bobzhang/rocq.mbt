// C primitives of src/nativepipe: the native compiler's worker process
// (src/nativeworker), started with posix_spawn and connected by two pipes.

#include <errno.h>
#include <fcntl.h>
#include <signal.h>
#include <spawn.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

#include "moonbit.h"

extern char **environ;

static int to_worker = -1;   // the worker's stdin
static int from_worker = -1; // the worker's stdout
static pid_t worker_pid = -1;

// [path] is NUL-terminated by the caller.
MOONBIT_FFI_EXPORT int rocq_np_is_file(moonbit_bytes_t path) {
  struct stat st;
  return stat((const char *)path, &st) == 0 && S_ISREG(st.st_mode) &&
         access((const char *)path, X_OK) == 0;
}

MOONBIT_FFI_EXPORT void rocq_np_close(void) {
  if (to_worker >= 0) close(to_worker);
  if (from_worker >= 0) close(from_worker);
  to_worker = from_worker = -1;
  if (worker_pid > 0) {
    kill(worker_pid, SIGKILL);
    waitpid(worker_pid, NULL, 0);
  }
  worker_pid = -1;
}

// Starts the worker [path] (NUL-terminated); 0 on success, else errno.
MOONBIT_FFI_EXPORT int rocq_np_spawn(moonbit_bytes_t path) {
  int in[2], out[2];
  rocq_np_close();
  if (pipe(in) != 0) return errno;
  if (pipe(out) != 0) {
    int e = errno;
    close(in[0]);
    close(in[1]);
    return e;
  }
  posix_spawn_file_actions_t fa;
  posix_spawn_file_actions_init(&fa);
  posix_spawn_file_actions_adddup2(&fa, in[0], 0);
  posix_spawn_file_actions_adddup2(&fa, out[1], 1);
  posix_spawn_file_actions_addclose(&fa, in[1]);
  posix_spawn_file_actions_addclose(&fa, out[0]);
  char *argv[] = {(char *)path, NULL};
  pid_t pid;
  int r = posix_spawn(&pid, (const char *)path, &fa, NULL, argv, environ);
  posix_spawn_file_actions_destroy(&fa);
  close(in[0]);
  close(out[1]);
  if (r != 0) {
    close(in[1]);
    close(out[0]);
    return r;
  }
  // Rocq's ends are not inherited by later children
  fcntl(in[1], F_SETFD, FD_CLOEXEC);
  fcntl(out[0], F_SETFD, FD_CLOEXEC);
  // a write to a dead worker must fail with EPIPE, not kill Rocq
#ifdef F_SETNOSIGPIPE
  fcntl(in[1], F_SETNOSIGPIPE, 1);
#else
  {
    struct sigaction sa;
    if (sigaction(SIGPIPE, NULL, &sa) == 0 && sa.sa_handler == SIG_DFL)
      signal(SIGPIPE, SIG_IGN);
  }
#endif
  to_worker = in[1];
  from_worker = out[0];
  worker_pid = pid;
  return 0;
}

// Writes [len] bytes of [buf]; 0 on success, -1 on error.
MOONBIT_FFI_EXPORT int rocq_np_write(moonbit_bytes_t buf, int len) {
  int off = 0;
  while (off < len) {
    ssize_t n = write(to_worker, buf + off, (size_t)(len - off));
    if (n < 0) {
      if (errno == EINTR) continue;
      return -1;
    }
    off += (int)n;
  }
  return 0;
}

// Reads exactly [len] bytes into [buf]; 0 on success, -1 on error or EOF.
MOONBIT_FFI_EXPORT int rocq_np_read(moonbit_bytes_t buf, int len) {
  int off = 0;
  while (off < len) {
    ssize_t n = read(from_worker, buf + off, (size_t)(len - off));
    if (n < 0) {
      if (errno == EINTR) continue;
      return -1;
    }
    if (n == 0) return -1;
    off += (int)n;
  }
  return 0;
}
