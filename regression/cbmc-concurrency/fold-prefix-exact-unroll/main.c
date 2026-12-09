#include <assert.h>
#include <pthread.h>

char __VERIFIER_nondet_char(void);
int a[300];
int c;

void *t(void *arg)
{
  if(a[299] == 1)
    c = c + 1; // data race with main
  return 0;
}

int main()
{
  int x = (int)__VERIFIER_nondet_char();
  for(int i = 0; i < 300; i++)
    a[i] = 1;
  pthread_t id;
  pthread_create(&id, 0, t, &x);
  c = 2;
  return 0;
}
