#include <pthread.h>
#include <stdlib.h>
/* Writes through a pointer to one heap object, from two threads: a race.
   --clock-por-rf exempted only blocks whose write address another thread
   also writes, which missed writes through v (singleton-b.i): the reduction
   kept a schedule without the race and lost it. */
char *v;
void *t1(void *arg)
{
  v = malloc(1);
  return 0;
}
void *t2(void *arg)
{
  v[0] = 'X';
  return 0;
}
void *t3(void *arg)
{
  v[0] = 'Y';
  return 0;
}
int main(void)
{
  pthread_t a, b, c, d;
  pthread_create(&a, 0, t1, 0);
  pthread_join(a, 0);
  if(!v)
    return 0;
  pthread_create(&b, 0, t2, 0);
  pthread_create(&c, 0, t3, 0);
  pthread_create(&d, 0, t2, 0);
  pthread_join(b, 0);
  pthread_join(c, 0);
  pthread_join(d, 0);
  return 0;
}
