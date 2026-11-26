#include <pthread.h>
extern int __VERIFIER_nondet_int(void);
int a[200]; int J; pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;
void *t(void *p) { pthread_mutex_lock(&m); a[J] = a[J] + 1; pthread_mutex_unlock(&m); return 0; }
int main() { J = __VERIFIER_nondet_int(); __CPROVER_assume(J >= 0 && J < 200);
  pthread_t h1, h2; pthread_create(&h1, 0, t, 0); pthread_create(&h2, 0, t, 0); pthread_join(h1, 0); pthread_join(h2, 0);
  __CPROVER_assert(a[J] == 2, "s11"); return 0; }
