#include <pthread.h>
extern int __VERIFIER_nondet_int(void);
int a[200]; int J;
void *t(void *p) { a[J] = 5; return 0; }
int main() { J = __VERIFIER_nondet_int(); __CPROVER_assume(J >= 0 && J < 200);
  pthread_t h; pthread_create(&h, 0, t, 0); int x = a[J]; int y = a[J]; pthread_join(h, 0); int z = a[J];
  __CPROVER_assert(!(x == 5 && z == 0), "c6"); return 0; }
