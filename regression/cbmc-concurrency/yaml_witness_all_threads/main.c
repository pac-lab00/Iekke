// Every thread main creates is named in the YAML witness, not only the
// thread that fails: here the failure needs the writer as well.
#include <assert.h>
#include <pthread.h>
void reach_error() { assert(0); }
int x;
void *writer(void *arg)
{
  x = 1;
  return 0;
}
void *reader(void *arg)
{
  if(x == 1)
    reach_error();
  return 0;
}
int main(void)
{
  pthread_t a, b;
  pthread_create(&a, 0, writer, 0);
  pthread_create(&b, 0, reader, 0);
  return 0;
}
