#include <pthread.h>
#include <stdlib.h>
extern int __VERIFIER_nondet_int(void);
int *datas;
void *t(void *arg) { int i = (int)(long)arg; datas[i] = 1; return 0; }
int main() {
  int n = __VERIFIER_nondet_int();
  if(n < 2 || n > 1000) return 0;
  datas = malloc(n * sizeof(int));
  if(datas == 0) return 0;
  pthread_t a, b;
  pthread_create(&a, 0, t, (void *)0);
  pthread_create(&b, 0, t, (void *)1);
  return 0;
}
