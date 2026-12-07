// A declaration with the call as initialiser assigns the call to a return
// value temporary, then the variable from it: the assumption names the
// variable (n == 2147483647), not the temporary.
#include <pthread.h>
extern int __VERIFIER_nondet_int(void);
int x;
void *thr(void *arg)
{
  x = x + 1;
  return 0;
}
int main(void)
{
  pthread_t t;
  int n = __VERIFIER_nondet_int();
  x = n;
  if(x < 2147483647)
    return 0;
  pthread_create(&t, 0, thr, 0);
  pthread_join(t, 0);
  return 0;
}
