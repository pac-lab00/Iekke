#include <assert.h>
#include <pthread.h>

int a[20];
struct { int x, y; } s;
pthread_mutex_t m[30];

void *t(void *arg)
{
  pthread_mutex_lock(&m[7]);
  assert(a[7] == 7 && a[19] == 19 && s.x == 3 && s.y == 0);
  pthread_mutex_unlock(&m[7]);
  return 0;
}

int main()
{
  for(int i = 0; i < 30; i++)
    pthread_mutex_init(&m[i], 0);
  for(int i = 0; i < 20; i++)
    a[i] = i;
  s.x = 1;
  s.x = s.x + 2;
  pthread_t id;
  pthread_create(&id, 0, t, 0);
  return 0;
}
