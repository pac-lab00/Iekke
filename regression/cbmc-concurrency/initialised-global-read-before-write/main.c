#include <assert.h>
#include <pthread.h>

// g is initialised to 7 before main. The thread may read it before main's
// write (x == 7) or after it (x == 5), never anything else. The write chain
// of an object initialised before main starts from that initialisation's
// value, not from a free initial value: either gives the same executions,
// since no read can run before the initialisation.
int g = 7;

void *t(void *arg)
{
  int x = g;
  assert(x == 7 || x == 5);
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
