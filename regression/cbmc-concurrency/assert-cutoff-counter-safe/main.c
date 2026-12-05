#include <pthread.h>
void reach_error() { __CPROVER_assert(0, "error"); }
void abort(void);
void __VERIFIER_assert(int cond) { if(!cond) { reach_error(); abort(); } }
pthread_mutex_t L = PTHREAD_MUTEX_INITIALIZER;
pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;
int g;
void *t_fun(void *arg)
{
  pthread_mutex_lock(&m);
  pthread_mutex_lock(&L); g++; pthread_mutex_unlock(&L);
  pthread_mutex_lock(&L); g--; pthread_mutex_unlock(&L);
  pthread_mutex_unlock(&m);
  return NULL;
}
int main(void)
{
  pthread_t t_ids[10000];
  for(int i = 0; i < 10000; i++)
    pthread_create(&t_ids[i], NULL, t_fun, NULL);
  pthread_mutex_lock(&m);
  pthread_mutex_lock(&L); __VERIFIER_assert(g == 0); pthread_mutex_unlock(&L);
  pthread_mutex_unlock(&m);
  for(int i = 0; i < 10000; i++)
    pthread_join(t_ids[i], NULL);
  return 0;
}
