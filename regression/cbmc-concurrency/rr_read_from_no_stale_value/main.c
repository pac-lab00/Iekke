#include <pthread.h>
#include <assert.h>
int x = 0;
void *t(void *a)
{
  assert(x == 0);
  return 0;
}
int main(void)
{
  pthread_t id;
  x = 5;
  x = 0;
  pthread_create(&id, 0, t, 0);
  return 0;
}
