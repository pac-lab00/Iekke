#include <pthread.h>
int f0, f1, turn, cs;
void *t0(void *p) { while (f1 == 1) ; f0 = 1; cs++; __CPROVER_assert(cs == 1, "v3"); cs--; f0 = 0; return 0; }
void *t1(void *p) { while (f0 == 1) ; f1 = 1; cs++; __CPROVER_assert(cs == 1, "v3b"); cs--; f1 = 0; return 0; }
int main() { pthread_t a, b; pthread_create(&a, 0, t0, 0); pthread_create(&b, 0, t1, 0); return 0; }
