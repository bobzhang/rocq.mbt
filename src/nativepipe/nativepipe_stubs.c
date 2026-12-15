// C primitives of src/nativepipe: the native compiler's worker process
// (src/nativeworker), started with posix_spawn and connected by two pipes.

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdio.h>
#include <signal.h>
#include <spawn.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

#include "moonbit.h"

#ifdef __APPLE__
#include <mach-o/dyld.h>
#endif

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
    while (waitpid(worker_pid, NULL, 0) < 0 && errno == EINTR) {
    }
  }
  worker_pid = -1;
}

// Moves [*fd] to a descriptor >= 3 with close-on-exec (so that the
// dup2s onto 0 and 1 below cannot clobber it, and no pipe end is inherited
// besides the child's 0 and 1); 0 on success, else errno.
static int np_move_fd(int *fd) {
  int n = fcntl(*fd, F_DUPFD_CLOEXEC, 3);
  if (n < 0) return errno;
  close(*fd);
  *fd = n;
  return 0;
}

static void np_close_pipes(int in[2], int out[2]) {
  close(in[0]);
  close(in[1]);
  close(out[0]);
  close(out[1]);
}

// Starts the worker [path] (NUL-terminated); 0 on success, else errno.
MOONBIT_FFI_EXPORT int rocq_np_spawn(moonbit_bytes_t path) {
  int in[2], out[2], e;
  rocq_np_close();
  if (pipe(in) != 0) return errno;
  if (pipe(out) != 0) {
    e = errno;
    close(in[0]);
    close(in[1]);
    return e;
  }
  if ((e = np_move_fd(&in[0])) || (e = np_move_fd(&in[1])) ||
      (e = np_move_fd(&out[0])) || (e = np_move_fd(&out[1]))) {
    np_close_pipes(in, out);
    return e;
  }
  posix_spawn_file_actions_t fa;
  if ((e = posix_spawn_file_actions_init(&fa)) != 0) {
    np_close_pipes(in, out);
    return e;
  }
  // dup2 clears close-on-exec on 0 and 1; the original descriptors are
  // closed by exec
  if ((e = posix_spawn_file_actions_adddup2(&fa, in[0], 0)) != 0 ||
      (e = posix_spawn_file_actions_adddup2(&fa, out[1], 1)) != 0) {
    posix_spawn_file_actions_destroy(&fa);
    np_close_pipes(in, out);
    return e;
  }
  char *argv[] = {(char *)path, NULL};
  // the environment, plus ROCQ_NATIVE_PARENT=<our pid>: the worker exits
  // when its parent is no longer this process (see nativeworker_stubs.c)
  size_t nenv = 0;
  while (environ[nenv] != NULL) nenv++;
  char **envp = malloc(sizeof(char *) * (nenv + 2));
  char parent[64];
  if (envp == NULL) {
    posix_spawn_file_actions_destroy(&fa);
    np_close_pipes(in, out);
    return ENOMEM;
  }
  size_t k = 0;
  for (size_t i = 0; i < nenv; i++) {
    if (strncmp(environ[i], "ROCQ_NATIVE_PARENT=", 19) != 0) envp[k++] = environ[i];
  }
  snprintf(parent, sizeof(parent), "ROCQ_NATIVE_PARENT=%ld", (long)getpid());
  envp[k++] = parent;
  envp[k] = NULL;
  pid_t pid;
  int r = posix_spawn(&pid, (const char *)path, &fa, NULL, argv, envp);
  free(envp);
  posix_spawn_file_actions_destroy(&fa);
  close(in[0]);
  close(out[1]);
  if (r != 0) {
    close(in[1]);
    close(out[0]);
    return r;
  }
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

// The absolute path of [path] (NUL-terminated) in [buf] (NUL-terminated,
// of size [len]); 0 on success, -1 on error.
MOONBIT_FFI_EXPORT int rocq_np_realpath(moonbit_bytes_t path,
                                        moonbit_bytes_t buf, int len) {
  char r[PATH_MAX];
  if (realpath((const char *)path, r) == NULL) return -1;
  size_t n = strlen(r);
  if ((int)n + 1 > len) return -1;
  memcpy(buf, r, n + 1);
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

// The path of the running executable (as src/toplevel/os_stubs.c finds it)
// in [buf] (NUL-terminated, of size [len]); 0 on success, -1 on error.
MOONBIT_FFI_EXPORT int rocq_np_exe_path(moonbit_bytes_t buf, int len) {
  char path[PATH_MAX + 1];
#ifdef __APPLE__
  uint32_t size = sizeof(path);
  if (_NSGetExecutablePath(path, &size) != 0) return -1;
#else
  ssize_t n = readlink("/proc/self/exe", path, PATH_MAX);
  if (n <= 0) return -1;
  path[n] = '\0';
#endif
  size_t l = strlen(path);
  if ((int)l + 1 > len) return -1;
  memcpy(buf, path, l + 1);
  return 0;
}
