#include <pthread.h>
pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;
int g;
int a[4];
int k;
void *t_fun(void *arg)
{
  pthread_mutex_lock(&m);
  g++;
  a[k] = 1;
  if(g > 5)
    g = 0;
  pthread_mutex_unlock(&m);
  return NULL;
}
int main(void)
{
  pthread_t t_ids[10000];
  for(int i = 0; i < 10000; i++)
    pthread_create(&t_ids[i], NULL, t_fun, NULL);
  pthread_mutex_lock(&m);
  g = 1;
  pthread_mutex_unlock(&m);
  for(int i = 0; i < 10000; i++)
    pthread_join(t_ids[i], NULL);
  return 0;
}
