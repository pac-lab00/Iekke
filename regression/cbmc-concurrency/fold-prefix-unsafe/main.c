#include <assert.h>
#include <pthread.h>

int a[20];
pthread_mutex_t m[30];

void *t(void *arg)
{
  assert(a[7] == 7);
  return 0;
}

int main()
{
  for(int i = 0; i < 30; i++)
    pthread_mutex_init(&m[i], 0);
  for(int i = 0; i < 20; i++)
    a[i] = i;
  pthread_t id;
  pthread_create(&id, 0, t, 0);
  a[7] = 0;
  return 0;
}
