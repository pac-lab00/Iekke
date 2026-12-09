#include <assert.h>
#include <pthread.h>

int a[300];

void *t(void *arg)
{
  assert(a[299] == 1 && a[0] == 1);
  return 0;
}

int main()
{
  for(int i = 0; i < 300; i++)
    a[i] = 1;
  pthread_t id;
  pthread_create(&id, 0, t, 0);
  return 0;
}
