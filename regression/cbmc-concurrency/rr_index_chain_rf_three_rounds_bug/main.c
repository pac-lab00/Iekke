#include <assert.h>
#include <pthread.h>
/* The bug needs three rounds of the schedule main, t: t writes x=1;
   main reads it and writes y=1; t reads y and writes x=2; main reads x==2.
   Each hand-over back to main starts a new round. */
int x, y;
void *t(void *arg)
{
  x = 1;
  if(y == 1)
    x = 2;
  return 0;
}
int main(void)
{
  pthread_t id;
  pthread_create(&id, 0, t, 0);
  if(x == 1)
  {
    y = 1;
    if(x == 2)
      assert(0);
  }
  return 0;
}
