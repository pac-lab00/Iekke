#include <pthread.h>
int x, y;
void *t1(void *a) { x = 1; y = 1; int r = x; return 0; }
void *t2(void *a) { int s = y; x = 2; int u = y; return 0; }
int main() { pthread_t a, b; pthread_create(&a, 0, t1, 0); pthread_create(&b, 0, t2, 0); pthread_join(a, 0); pthread_join(b, 0); __CPROVER_assert(0, "all"); return 0; }
