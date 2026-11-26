#include <pthread.h>
extern int __VERIFIER_nondet_int(void);
int a[200]; int I, J;
void *t1(void *p) { a[I] = 1; return 0; }
void *t2(void *p) { a[J] = 2; return 0; }
int main() { I = __VERIFIER_nondet_int(); J = __VERIFIER_nondet_int(); __CPROVER_assume(I >= 0 && I < 200 && J >= 0 && J < 200 && I != J);
  pthread_t h1, h2; pthread_create(&h1, 0, t1, 0); pthread_create(&h2, 0, t2, 0); return 0; }
