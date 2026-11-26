#include <pthread.h>
int a[200];
void *t1(void *p) { a[3] = 1; return 0; }
void *t2(void *p) { a[3] = 2; return 0; }
int main() { pthread_t h1, h2; pthread_create(&h1, 0, t1, 0); pthread_create(&h2, 0, t2, 0); return 0; }
