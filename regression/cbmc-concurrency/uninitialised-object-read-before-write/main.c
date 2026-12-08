#include <assert.h>
#include <pthread.h>

// v is a local of main with no initialiser: its value is unknown. The
// thread can read it before main's write, and then it holds any value, so
// the assertion fails. A chain that started from the first write's value
// would make x always 5 and miss the bug.
int *p;

void *t(void *arg)
{
  int x = *p;
  assert(x == 5);
  return 0;
}

int main(void)
{
  int v;
  p = &v;
  pthread_t id;
  pthread_create(&id, 0, t, 0);
  v = 5;
  pthread_join(id, 0);
  return 0;
}
