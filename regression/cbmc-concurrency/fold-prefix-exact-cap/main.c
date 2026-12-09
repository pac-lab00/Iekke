#include <pthread.h>

int x;

void *t(void *arg)
{
  return 0;
}

int main()
{
  int k = 0;
  while(1)
    k++;
  pthread_t id;
  pthread_create(&id, 0, t, 0);
  return 0;
}
