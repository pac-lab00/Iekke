#include <pthread.h>
int a[10];
void *t(void *p) { a[4] = 7; a[5] = 8; return 0; }
int main() { pthread_t h; pthread_create(&h, 0, t, 0); a[4] = 1; pthread_join(h, 0);
  __CPROVER_assert(a[5] == 8, "k4"); return 0; }
