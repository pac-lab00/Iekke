#include <assert.h>
#include <pthread.h>

// ep is never set: ep->f is the failed object ep$object, which nothing
// initialises. main writes 3 there only if c holds, then creates the thread,
// then writes 5. If c fails the thread can read the unknown initial value:
// the assertion fails. A first write under a condition may never run, so it
// must not start the chain.
struct s
{
  int a;
  int f;
};
extern struct s *ep;
int nondet_int(void);

void *t(void *arg)
{
  int x = ep->f;
  assert(x == 3 || x == 5);
  return 0;
}

int main(void)
{
  if(nondet_int())
    ep->f = 3;
  pthread_t id;
  pthread_create(&id, 0, t, 0);
  ep->f = 5;
  pthread_join(id, 0);
  return 0;
}
