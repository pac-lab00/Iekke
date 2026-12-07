#include <pthread.h>
#include <assert.h>
int x; int a = -1, b = -1;
void *t1(void *p) { __CPROVER_atomic_begin(); a = x; if(a == 7) x = 1; __CPROVER_atomic_end(); return 0; }
void *t2(void *p) { __CPROVER_atomic_begin(); b = x; if(b == 7) x = 1; __CPROVER_atomic_end(); return 0; }
int main() { x = 0; pthread_t i, j; pthread_create(&i, 0, t1, 0); pthread_create(&j, 0, t2, 0);
  pthread_join(i, 0); pthread_join(j, 0); assert(!(a == 0 && b == 0)); return 0; }
