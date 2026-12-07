// The ldv-linux adutux pattern: a thread reads a field twice through a
// pointer symex cannot resolve (here an extern pointer nothing sets), so both
// loads read the failed object ep$object, which nothing initialises or
// writes: tmp = dev->udev; ldv_assert(tmp == dev->udev). Nothing stores
// between the two loads, so they read the same value, whatever it is.
#include <assert.h>
#include <pthread.h>
struct s
{
  int a;
  int f;
};
extern struct s *ep;
int g;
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
  g = 1;
  pthread_join(id, 0);
  return 0;
}
