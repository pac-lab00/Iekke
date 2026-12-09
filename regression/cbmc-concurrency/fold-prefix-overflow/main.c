#include <pthread.h>

int a[20];
int y = 2147483600;

void *t(void *arg)
{
  return 0;
}

int main()
{
  for(int i = 0; i < 20; i++)
  {
    a[i] = i;
    y = y + 5;
  }
  pthread_t id;
  pthread_create(&id, 0, t, 0);
  return 0;
}
