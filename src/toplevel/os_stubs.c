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

// The persistent caches of micromega (plugins/micromega/persistent_cache.ml):
// compilations running at the same time share these files, so they are read
// and appended to under a lock of their first byte (Unix.lockf), as upstream.
#include <fcntl.h>
#include <sys/stat.h>

static int pcache_lock(int fd, int cmd, short type) {
  struct flock l;
  memset(&l, 0, sizeof(l));
  l.l_type = type;
  l.l_whence = SEEK_SET;
  l.l_start = 0;
  l.l_len = 1;
  int r;
  do {
    r = fcntl(fd, cmd, &l);
  } while (r == -1 && errno == EINTR);
  return r == 0;
}

static int pcache_pread(int fd, void *buf, size_t len, off_t pos) {
  size_t n = 0;
  while (n < len) {
    ssize_t r = pread(fd, (char *)buf + n, len - n, pos + (off_t)n);
    if (r == -1 && errno == EINTR) continue;
    if (r <= 0) return 0;
    n += (size_t)r;
  }
  return 1;
}

// [len] bytes at [pos], or the empty array.
static moonbit_bytes_t pcache_read(int fd, off_t len, off_t pos, int *ok) {
  if (len >= 0 && len <= INT32_MAX) {
    moonbit_bytes_t res = moonbit_make_bytes((int32_t)len, 0);
    if (pcache_pread(fd, res, (size_t)len, pos)) {
      *ok = 1;
      return res;
    }
    moonbit_decref(res);
  }
  return moonbit_make_bytes(0, 0);
}

// The contents of a file, created if it does not exist. [ok[0]] is set if it
// could be read.
MOONBIT_FFI_EXPORT moonbit_bytes_t rocq_toplevel_pcache_read(
    moonbit_bytes_t path, int32_t *ok) {
  int done = 0;
  moonbit_bytes_t res = NULL;
  int fd = open((const char *)path, O_RDONLY | O_CREAT | O_CLOEXEC, 0666);
  if (fd != -1) {
    struct stat st;
    if (pcache_lock(fd, F_SETLKW, F_RDLCK) && fstat(fd, &st) == 0) {
      res = pcache_read(fd, st.st_size, 0, &done);
    }
    close(fd);  // releases the lock
  }
  ok[0] = done;
  return res ? res : moonbit_make_bytes(0, 0);
}

// The bytes after the big-endian 32-bit length at [pos].
MOONBIT_FFI_EXPORT moonbit_bytes_t rocq_toplevel_pcache_read_blob(
    moonbit_bytes_t path, int32_t pos, int32_t *ok) {
  int done = 0;
  moonbit_bytes_t res = NULL;
  int fd = open((const char *)path, O_RDONLY | O_CLOEXEC);
  if (fd != -1) {
    unsigned char h[4];
    struct stat st;
    if (pcache_lock(fd, F_SETLKW, F_RDLCK) && fstat(fd, &st) == 0 &&
        pcache_pread(fd, h, 4, pos)) {
      off_t len = ((off_t)h[0] << 24) | (h[1] << 16) | (h[2] << 8) | h[3];
      if (len <= st.st_size - pos - 4) {
        res = pcache_read(fd, len, (off_t)pos + 4, &done);
      }
    }
    close(fd);
  }
  ok[0] = done;
  return res ? res : moonbit_make_bytes(0, 0);
}

// Appends to a file, or replaces its contents ([trunc]). 0 if the file could
// not be opened.
MOONBIT_FFI_EXPORT int rocq_toplevel_pcache_write(moonbit_bytes_t path,
                                                  moonbit_bytes_t data,
                                                  int32_t len, int trunc) {
  int fd = open((const char *)path, O_WRONLY | O_APPEND | O_CREAT | O_CLOEXEC,
                0666);
  if (fd == -1) return 0;
  if (pcache_lock(fd, F_SETLKW, F_WRLCK)) {
    int32_t n = 0;
    if (trunc && ftruncate(fd, 0) == -1) n = len;
    while (n < len) {
      ssize_t r = write(fd, data + n, (size_t)(len - n));
      if (r == -1 && errno == EINTR) continue;
      if (r <= 0) break;
      n += (int32_t)r;
    }
  }
  close(fd);
  return 1;
}
