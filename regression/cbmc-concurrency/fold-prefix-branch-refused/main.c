#include <assert.h>
#include <pthread.h>

int a[20];
int x;

void *t(void *arg)
{
  assert(x != 2);
  return 0;
}

int main()
{
  int u;
  for(int i = 0; i < 20; i++)
    a[i] = i;
  if(u > 0)
    x = 2;
  pthread_t id;
  pthread_create(&id, 0, t, 0);
  return 0;
}
