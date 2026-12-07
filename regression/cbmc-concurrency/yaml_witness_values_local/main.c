// A value read into a local variable stays a function_return waypoint:
// Dartagnan reads an assumption over a local it keeps in a register as false
// and rejects the witness.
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
  int n;
  n = __VERIFIER_nondet_int();
  x = n;
  if(x < 2147483647)
    return 0;
  pthread_create(&t, 0, thr, 0);
  pthread_join(t, 0);
  return 0;
}
