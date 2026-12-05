
// Control: unqualified int, racy.
#include <pthread.h>

int x;

void *thr(void *arg) {
  (void)arg;
  x = 1; // RACE
  return 0;
}

int main(void) {
  pthread_t id;
  pthread_create(&id, 0, thr, 0);
  x = 2; // RACE
  pthread_join(id, 0);
  return 0;
}
