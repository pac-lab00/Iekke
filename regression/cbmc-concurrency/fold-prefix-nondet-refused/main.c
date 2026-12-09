#include <assert.h>
#include <pthread.h>

int __VERIFIER_nondet_int(void);
int a[20];
int x;

void *t(void *arg)
{
  assert(x != 5 || a[3] != 3);
  return 0;
}

int main()
{
  for(int i = 0; i < 20; i++)
    a[i] = i;
  x = __VERIFIER_nondet_int();
  pthread_t id;
  pthread_create(&id, 0, t, 0);
  return 0;
}
