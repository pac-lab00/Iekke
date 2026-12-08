#include <assert.h>
#include <pthread.h>

// z has static storage and no initialiser, so it is zero before main. The
// thread reads it before main's write (0) or after it (5), never anything
// else.
int z;

void *t(void *arg)
{
  int x = z;
  assert(x == 0 || x == 5);
  return 0;
}

int main(void)
{
  pthread_t id;
  pthread_create(&id, 0, t, 0);
  z = 5;
  pthread_join(id, 0);
  return 0;
}
