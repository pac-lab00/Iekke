#include <pthread.h>
pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;
int x;
void *t(void *p) { pthread_mutex_lock(&m); x = 1; pthread_mutex_unlock(&m); return 0; }
int main() { pthread_t h; pthread_create(&h, 0, t, 0);
  while (pthread_mutex_trylock(&m)) { }
  __CPROVER_assert(x != 1, "bug"); x = 2; pthread_mutex_unlock(&m); return 0; }
