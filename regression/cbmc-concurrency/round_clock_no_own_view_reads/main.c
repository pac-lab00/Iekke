#include <pthread.h>
int g = 0;
int h = 0;
void *t(void *a) { h = 1; return 0; }
int main(void)
{
  pthread_t id;
  pthread_create(&id, 0, t, 0);
  g = 1;
  int x = g;
  pthread_join(id, 0);
  return x;
}
