#include <pthread.h>
int c; pthread_mutex_t m = PTHREAD_MUTEX_INITIALIZER;
void *t(void *p) { for (int i = 0; i < 4; i++) { pthread_mutex_lock(&m); c = c + 1; pthread_mutex_unlock(&m); } return 0; }
int main() { pthread_t a, b, d; pthread_create(&a, 0, t, 0); pthread_create(&b, 0, t, 0); pthread_create(&d, 0, t, 0);
  pthread_join(a, 0); pthread_join(b, 0); pthread_join(d, 0); __CPROVER_assert(c != 12, "v8"); return 0; }
