#include <assert.h>
#include <pthread.h>

// g is initialised to 7 before main. The thread can read it before main's
// write, so x == 7 is reachable and the assertion fails: the read before
// the first program write sees the initialiser, not the written value.
int g = 7;

void *t(void *arg)
{
  int x = g;
  assert(x == 5);
  return 0;
}

int main(void)
{
  pthread_t id;
  pthread_create(&id, 0, t, 0);
  g = 5;
  pthread_join(id, 0);
  return 0;
}
