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
