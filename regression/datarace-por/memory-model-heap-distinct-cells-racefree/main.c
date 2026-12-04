#include <pthread.h>
#include <stdlib.h>

extern int __VERIFIER_nondet_int(void);

int *data;

void *t0(void *arg)
{
  data[0] = 1;
  return 0;
}

void *t1(void *arg)
{
  data[1] = 1;
  return 0;
}

int main(void)
{
  int n = __VERIFIER_nondet_int();
  if(n < 2 || n > 1000)
    return 0;
  data = malloc(n * sizeof(int));
  pthread_t a, b;
  pthread_create(&a, 0, t0, 0);
  pthread_create(&b, 0, t1, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  return 0;
}
