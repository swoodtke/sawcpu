// Prints the screen as numbers at every wait_frame(); the key stays up.
#include <stdio.h>
extern long screen[256];
void wait_frame(void) { for (int i = 0; i < 256; i++) printf("%ld%c", screen[i], i == 255 ? '\n' : ' '); fflush(stdout); }
