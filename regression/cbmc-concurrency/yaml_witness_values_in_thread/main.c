// A value read from __VERIFIER_nondet_* once a thread exists stays a
// function_return waypoint over the call: an assumption over the variable
// would read it in a witness expression, which can race with the other
// thread (sv-witnesses, Witness-Format.md: such a witness is invalid).
#include <pthread.h>
extern int __VERIFIER_nondet_int(void);
int x;
void *thr(void *arg)
{
  x = 1;
  return 0;
}
int main(void)
{
  pthread_t t;
  pthread_create(&t, 0, thr, 0);
  x = __VERIFIER_nondet_int();
  if(x < 2147483647)
    return 0;
  x = x + 1;
  return 0;
}
