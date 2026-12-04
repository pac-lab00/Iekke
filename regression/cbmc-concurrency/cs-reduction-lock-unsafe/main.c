#include <assert.h>
#include <pthread.h>

pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;
int x;

void *worker(void *arg)
{
  pthread_mutex_lock(&m);
  x = x + 1;
  x = x + 1;
  pthread_mutex_unlock(&m);
  return 0;
}

int main(void)
{
  pthread_t a, b;
  pthread_create(&a, 0, worker, 0);
  pthread_create(&b, 0, worker, 0);
  pthread_mutex_lock(&m);
  // reachable: main may take the lock after exactly one worker
  assert(x != 2);
  pthread_mutex_unlock(&m);
  return 0;
}
