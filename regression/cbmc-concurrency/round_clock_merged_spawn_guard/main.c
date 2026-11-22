#include <pthread.h>
#include <assert.h>
int g = 0;
_Bool nondet_bool();
void *t(void *a) { assert(g == 1); return 0; }
int main()
{
  pthread_t id;
  if(nondet_bool()) { pthread_create(&id, 0, t, 0); g = 1; }
  else { g = 1; pthread_create(&id, 0, t, 0); }
  return 0;
}
