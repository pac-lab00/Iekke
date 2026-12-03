#include <pthread.h>
#include <assert.h>
void reach_error(void) { assert(0); }
int x = 0, y = 0;
void *A(void *p) { x = 1; if(y == 1) x = 2; return 0; }
void *B(void *p) { if(x == 1) y = 1; if(x == 3) reach_error(); return 0; }
int main() { pthread_t a, b; pthread_create(&a, 0, A, 0); pthread_create(&b, 0, B, 0); pthread_join(a, 0); pthread_join(b, 0); return 0; }
