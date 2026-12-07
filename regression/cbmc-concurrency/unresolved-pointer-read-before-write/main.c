#include <assert.h>
#include <pthread.h>

// ep is never set, so symex cannot resolve it and ep->f is the failed object
// ep$object, which nothing initialises. main writes it once, after starting
// the thread. A thread that reads it before that write must not see the
// value the write will store: with main switched out right after
// pthread_create, x is the initial value and the second read is 5, so the
// assertion fails (stock CBMC: FAILED). The write chain used to start from
// the value of the first write, so x was already 5 and the bug was missed.
struct s
{
  int a;
  int f;
};
extern struct s *ep;

void *t(void *arg)
{
  int x = ep->f;
  assert(x == ep->f);
  return 0;
}

int main(void)
{
  pthread_t id;
  pthread_create(&id, 0, t, 0);
  ep->f = 5;
  pthread_join(id, 0);
  return 0;
}
