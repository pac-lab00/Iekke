#include <assert.h>
#include <pthread.h>

// main writes v = 3 before it creates the thread, then v = 5. The thread
// sees 3 or 5, never anything else. The chain of v starts from its first
// write: no thread exists before it and main does not read v before it.
int *p;

void *t(void *arg)
{
  int x = *p;
  assert(x == 3 || x == 5);
  return 0;
}

int main(void)
{
  int v = 3;
  p = &v;
  pthread_t id;
  pthread_create(&id, 0, t, 0);
  v = 5;
  pthread_join(id, 0);
  return 0;
}
