#include <pthread.h>
pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;
int c;
void *t_fun(void *p) { pthread_mutex_lock(&m); c++; pthread_mutex_unlock(&m); return 0; }
int main() {
  pthread_t t_ids[2]; for (int i=0; i<2; i++) pthread_create(&t_ids[i], NULL, t_fun, NULL);
  pthread_mutex_lock(&m); __CPROVER_assert(c != 2, "2 threads ran"); pthread_mutex_unlock(&m);
  return 0; }
