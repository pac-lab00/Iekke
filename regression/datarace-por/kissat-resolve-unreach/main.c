#include <assert.h>
#include <pthread.h>
/* Two properties: the first fails, the second holds. After the satisfiable
   answer for the first, CBMC solves again for the rest: in-process Kissat
   aborted there ("kissat_add: incremental solving not supported"). */
int x;
void *t(void *arg)
{
  x = 1;
  return 0;
}
int main(void)
{
  pthread_t id;
  pthread_create(&id, 0, t, 0);
  int a = x;
  pthread_join(id, 0);
  assert(a == 0);
  assert(x == 1);
  return 0;
}
