// C primitives of the toplevel's OS layer (os_hooks.mbt) that
// moonbitlang/x does not provide: chdir, getcwd and isatty.

#include <errno.h>
#include <limits.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#include "moonbit.h"

// [path] is NUL-terminated by the caller.
MOONBIT_FFI_EXPORT int rocq_toplevel_chdir(moonbit_bytes_t path) {
  return chdir((const char *)path) == 0 ? 0 : errno;
}

MOONBIT_FFI_EXPORT moonbit_bytes_t rocq_toplevel_getcwd(void) {
  char buf[PATH_MAX + 1];
  if (getcwd(buf, sizeof(buf)) == NULL) {
    return moonbit_make_bytes(0, 0);
  }
  size_t len = strlen(buf);
  moonbit_bytes_t res = moonbit_make_bytes((int32_t)len, 0);
  memcpy(res, buf, len);
  return res;
}

MOONBIT_FFI_EXPORT int rocq_toplevel_isatty(int fd) { return isatty(fd); }

MOONBIT_FFI_EXPORT moonbit_bytes_t rocq_toplevel_strerror(int err) {
  const char *msg = strerror(err);
  size_t len = strlen(msg);
  moonbit_bytes_t res = moonbit_make_bytes((int32_t)len, 0);
  memcpy(res, msg, len);
  return res;
}

#include <stdio.h>

MOONBIT_FFI_EXPORT void rocq_toplevel_fflush_stdout(void) { fflush(stdout); }

// [read(0, buf, len)]: the standard input (pipes and terminals do not
// support pread). Returns the number of bytes read, 0 at end of file, -1 on
// error.
MOONBIT_FFI_EXPORT int rocq_toplevel_read_stdin(moonbit_bytes_t buf, int len) {
  ssize_t n;
  do {
    n = read(0, buf, (size_t)len);
  } while (n < 0 && errno == EINTR);
  return (int)n;
}

// Unbuffered write of [len] bytes on the standard error.
MOONBIT_FFI_EXPORT void rocq_toplevel_write_stderr(moonbit_bytes_t buf, int len) {
  fflush(stdout);
  fwrite(buf, 1, (size_t)len, stderr);
  fflush(stderr);
}

// [rocq_toplevel_grow_stack args]: the stack of OCaml 5 programs grows up
// to 1 GiB (OCAMLRUNPARAM l), while the stack of the main thread of a C
// program is fixed when it starts, from RLIMIT_STACK (8 MiB by default).
// If the soft limit is below 1 GiB (or the hard limit, if lower), raise it
// and re-execute the program (the main thread's stack is sized at exec).
// [args] are the arguments of the program, each one NUL-terminated.
// Returns only if the program is not re-executed.

#include <sys/resource.h>
#ifdef __APPLE__
#include <mach-o/dyld.h>
#endif

#define ROCQ_STACK_ENV "ROCQ_STACK_REEXEC"

MOONBIT_FFI_EXPORT void rocq_toplevel_grow_stack(moonbit_bytes_t args) {
  if (getenv(ROCQ_STACK_ENV) != NULL) {
    // already re-executed: do not propagate the marker
    unsetenv(ROCQ_STACK_ENV);
    return;
  }
  struct rlimit rl;
  if (getrlimit(RLIMIT_STACK, &rl) != 0) return;
  rlim_t want = (rlim_t)1 << 30;
  if (rl.rlim_max != RLIM_INFINITY && rl.rlim_max < want) want = rl.rlim_max;
  if (rl.rlim_cur == RLIM_INFINITY || rl.rlim_cur >= want) return;
  char path[PATH_MAX + 1];
#ifdef __APPLE__
  uint32_t size = sizeof(path);
  if (_NSGetExecutablePath(path, &size) != 0) return;
#else
  ssize_t n = readlink("/proc/self/exe", path, PATH_MAX);
  if (n <= 0) return;
  path[n] = '\0';
#endif
  int32_t len = Moonbit_array_length(args);
  int argc = 0;
  for (int32_t i = 0; i < len; i++) {
    if (args[i] == 0) argc++;
  }
  char **argv = malloc(sizeof(char *) * (argc + 1));
  if (argv == NULL) return;
  int k = 0;
  int32_t start = 0;
  for (int32_t i = 0; i < len; i++) {
    if (args[i] == 0) {
      argv[k++] = (char *)args + start;
      start = i + 1;
    }
  }
  argv[argc] = NULL;
  struct rlimit old = rl;
  rl.rlim_cur = want;
  if (setrlimit(RLIMIT_STACK, &rl) != 0) {
    free(argv);
    return;
  }
  setenv(ROCQ_STACK_ENV, "1", 1);
  execv(path, argv);
  // exec failed: go on with the current stack
  unsetenv(ROCQ_STACK_ENV);
  setrlimit(RLIMIT_STACK, &old);
  free(argv);
}

// [System.get_time]'s clocks: Unix.gettimeofday and Unix.times (OCaml's
// Unix.times reads getrusage(RUSAGE_SELF)): 0 real, 1 user, 2 system.
#include <sys/resource.h>
#include <sys/time.h>

MOONBIT_FFI_EXPORT double rocq_toplevel_time(int kind) {
  if (kind == 0) {
    struct timeval tv;
    gettimeofday(&tv, NULL);
    return (double)tv.tv_sec + (double)tv.tv_usec / 1e6;
  } else {
    struct rusage ru;
    getrusage(RUSAGE_SELF, &ru);
    struct timeval t = kind == 1 ? ru.ru_utime : ru.ru_stime;
    return (double)t.tv_sec + (double)t.tv_usec / 1e6;
  }
}
