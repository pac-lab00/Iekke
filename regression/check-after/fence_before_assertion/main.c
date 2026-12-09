#include <assert.h>
#include <pthread.h>
int nondet_int(void);
int x;
void *t(void *a)
{
  int y = nondet_int();
  __sync_synchronize();
  assert(y != 7);
  return 0;
}
int main(void)
{
  pthread_t id;
  pthread_create(&id, 0, t, 0);
  x = 2;
  pthread_join(id, 0);
  return 0;
}
