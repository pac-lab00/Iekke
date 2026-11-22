#include <pthread.h>
unsigned value = 0;
unsigned flag = 0;
void __VERIFIER_atomic_CAS(unsigned *v, unsigned e, unsigned u, unsigned *r)
{
  if(*v == e)
  {
    flag = 1, *v = u, *r = 1;
  }
  else
  {
    *r = 0;
  }
}
void *inc(void *a)
{
  unsigned old, ok;
  old = value;
  __VERIFIER_atomic_CAS(&value, old, old + 1, &ok);
  return 0;
}
int main(void)
{
  pthread_t id;
  pthread_create(&id, 0, inc, 0);
  inc(0);
  return 0;
}
