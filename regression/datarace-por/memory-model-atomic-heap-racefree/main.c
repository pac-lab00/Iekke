#include <pthread.h>
#include <stdlib.h>

_Atomic int *A;

void *reader(void *arg)
{
  int r = A[0];
  (void)r;
  return 0;
}

void *writer(void *arg)
{
  A[0]++;
  return 0;
}

int main(void)
{
  A = malloc(2 * sizeof(_Atomic int));
  pthread_t a, b;
  pthread_create(&a, 0, reader, 0);
  pthread_create(&b, 0, writer, 0);
  pthread_join(a, 0);
  pthread_join(b, 0);
  return 0;
}
