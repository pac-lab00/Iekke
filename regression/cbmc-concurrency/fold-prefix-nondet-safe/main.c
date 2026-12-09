#include <assert.h>
#include <pthread.h>

int __VERIFIER_nondet_int(void);
void __VERIFIER_assume(int);
int a[20];
int x;

void *t(void *arg)
{
  assert(x < 5 && a[x] == x);
  return 0;
}

int main()
{
  for(int i = 0; i < 20; i++)
    a[i] = i;
  x = __VERIFIER_nondet_int();
  __VERIFIER_assume(x >= 0 && x < 5);
  pthread_t id;
  pthread_create(&id, 0, t, 0);
  return 0;
}
