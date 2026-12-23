// The host's side of the two pieces of hardware: a scripted keyboard and a
// screen that prints itself. argv is out of reach, so the script is a file.
#include <stdio.h>
#include <stdlib.h>
extern long screen[256];
extern long keys;
static FILE *script; static long frame, limit;
void wait_frame(void) {
  if (!script) { script = fopen(getenv("XC_KEYS"), "r"); if (!script || fscanf(script, "%ld", &limit) != 1) exit(9); }
  for (int i = 0; i < 256; i++) putchar('0' + (int)screen[i]);
  putchar('\n');
  if (frame++ == limit) { fflush(stdout); exit(0); }
  long k; if (fscanf(script, "%ld", &k) != 1) k = 0; keys = k;
}
