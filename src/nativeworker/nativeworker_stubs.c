// C primitives of src/nativeworker: binary I/O on the standard input and
// output (the pipes of src/nativepipe).

#include <errno.h>
#include <fcntl.h>
#include <unistd.h>

#include "moonbit.h"

// The protocol's output: a copy (>= 3, close-on-exec) of the original
// standard output, while fd 1 becomes a copy of the standard error, or
// /dev/null if there is none (so that nothing else printed by the worker
// reaches the pipe).
static int proto_out = 1;

MOONBIT_FFI_EXPORT void rocq_nw_init(void) {
  int fd = fcntl(1, F_DUPFD_CLOEXEC, 3);
  if (fd < 0) return;
  proto_out = fd;
  if (fcntl(2, F_GETFD) >= 0) {
    dup2(2, 1);
  } else {
    int nul = open("/dev/null", O_WRONLY);
    if (nul >= 0) {
      dup2(nul, 1);
      dup2(nul, 2);
      if (nul > 2) close(nul);
    } else {
      close(1);
    }
  }
}

// Reads exactly [len] bytes into [buf]; 0 on success, -1 on error or EOF.
MOONBIT_FFI_EXPORT int rocq_nw_read(moonbit_bytes_t buf, int len) {
  int off = 0;
  while (off < len) {
    ssize_t n = read(0, buf + off, (size_t)(len - off));
    if (n < 0) {
      if (errno == EINTR) continue;
      return -1;
    }
    if (n == 0) return -1;
    off += (int)n;
  }
  return 0;
}

// Writes [len] bytes of [buf]; 0 on success, -1 on error.
MOONBIT_FFI_EXPORT int rocq_nw_write(moonbit_bytes_t buf, int len) {
  int off = 0;
  while (off < len) {
    ssize_t n = write(proto_out, buf + off, (size_t)(len - off));
    if (n < 0) {
      if (errno == EINTR) continue;
      return -1;
    }
    off += (int)n;
  }
  return 0;
}
