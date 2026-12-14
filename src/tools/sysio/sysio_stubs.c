// C primitives of src/tools/sysio: the parts of OCaml's Stdlib/Sys/Unix
// that the command-line tools (rocq dep, doc, wc, tex, makefile, check)
// use and that moonbitlang/x does not provide.

#include <errno.h>
#include <fcntl.h>
#include <limits.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/wait.h>
#include <unistd.h>

#include "moonbit.h"

static moonbit_bytes_t sysio_bytes_of_cstr(const char *s) {
  size_t len = strlen(s);
  moonbit_bytes_t res = moonbit_make_bytes((int32_t)len, 0);
  memcpy(res, s, len);
  return res;
}

MOONBIT_FFI_EXPORT void rocq_sysio_write_stdout(moonbit_bytes_t buf, int len) {
  fwrite(buf, 1, (size_t)len, stdout);
}

MOONBIT_FFI_EXPORT void rocq_sysio_write_stderr(moonbit_bytes_t buf, int len) {
  fflush(stdout);
  fwrite(buf, 1, (size_t)len, stderr);
  fflush(stderr);
}

MOONBIT_FFI_EXPORT void rocq_sysio_flush_stdout(void) { fflush(stdout); }

MOONBIT_FFI_EXPORT moonbit_bytes_t rocq_sysio_getcwd(void) {
  char buf[PATH_MAX + 1];
  if (getcwd(buf, sizeof(buf)) == NULL) {
    return moonbit_make_bytes(0, 0);
  }
  return sysio_bytes_of_cstr(buf);
}

// [path] is NUL-terminated by the caller.
MOONBIT_FFI_EXPORT int rocq_sysio_chdir(moonbit_bytes_t path) {
  return chdir((const char *)path) == 0 ? 0 : errno;
}

MOONBIT_FFI_EXPORT moonbit_bytes_t rocq_sysio_strerror(int err) {
  return sysio_bytes_of_cstr(strerror(err));
}

MOONBIT_FFI_EXPORT int rocq_sysio_isatty(int fd) { return isatty(fd); }

// [Sys.command cmd] (OCaml: the exit code of /bin/sh -c cmd, 255 when the
// process was killed by a signal). [cmd] is NUL-terminated by the caller.
MOONBIT_FFI_EXPORT int rocq_sysio_command(moonbit_bytes_t cmd) {
  fflush(stdout);
  fflush(stderr);
  int status = system((const char *)cmd);
  if (status == -1) return 255;
  if (WIFEXITED(status)) return WEXITSTATUS(status);
  return 255;
}

// [mkstemps]: [templ] is a NUL-terminated buffer "...XXXXXX<suffix>",
// overwritten in place with the name of the created file. Returns 0 or
// errno.
MOONBIT_FFI_EXPORT int rocq_sysio_mkstemps(moonbit_bytes_t templ, int suffixlen) {
  int fd = mkstemps((char *)templ, suffixlen);
  if (fd < 0) return errno;
  close(fd);
  return 0;
}

// read(0, buf, len): number of bytes read, 0 at end of file, -1 on error.
MOONBIT_FFI_EXPORT int rocq_sysio_read_stdin(moonbit_bytes_t buf, int len) {
  ssize_t n;
  do {
    n = read(0, buf, (size_t)len);
  } while (n < 0 && errno == EINTR);
  return (int)n;
}

// [open_in_bin path]: open(2) read-only. Returns the descriptor, or -errno.
// [path] is NUL-terminated by the caller.
MOONBIT_FFI_EXPORT int rocq_sysio_open_rdonly(moonbit_bytes_t path) {
  int fd;
  do {
    fd = open((const char *)path, O_RDONLY);
  } while (fd < 0 && errno == EINTR);
  return fd < 0 ? -errno : fd;
}

// read(fd, buf, len): number of bytes read (0 at end of file), or -errno.
MOONBIT_FFI_EXPORT int rocq_sysio_read_fd(int fd, moonbit_bytes_t buf, int len) {
  ssize_t n;
  do {
    n = read(fd, buf, (size_t)len);
  } while (n < 0 && errno == EINTR);
  return n < 0 ? -errno : (int)n;
}

MOONBIT_FFI_EXPORT void rocq_sysio_close_fd(int fd) { close(fd); }
