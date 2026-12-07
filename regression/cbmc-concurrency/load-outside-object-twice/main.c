// The ldv-linux irda pattern (w83977af_ir, nsc-ircc): netdev_priv is
// dev + 3200, whole structs past the block, and the driver reads a field of
// its private state twice: io_speed = self->io.speed;
// ldv_assert(io_speed == self->io.speed). Nothing stores between the two
// loads, so they read the same value, whatever it is.
#include <assert.h>
#include <pthread.h>
#include <stdlib.h>
struct big { int a[64]; };
struct priv { int x; unsigned speed; };
struct big *dev;
void *t(void *arg)
{
  struct priv *self = (struct priv *)(dev + 3);
  unsigned speed = self->speed;
  assert(speed == self->speed);
  return 0;
}
int main(void)
{
  dev = malloc(sizeof(struct big));
  __CPROVER_assume(dev != 0);
  dev->a[0] = 1;
  pthread_t id;
  pthread_create(&id, 0, t, 0);
  dev->a[1] = 2;
  pthread_join(id, 0);
  return 0;
}
