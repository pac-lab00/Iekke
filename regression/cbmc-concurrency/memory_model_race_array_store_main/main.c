#include <pthread.h>
int a[200];
void *t1(void *p) { a[3] = 1; return 0; }
int main() { pthread_t h1; pthread_create(&h1, 0, t1, 0); a[3] = 2; return 0; }
