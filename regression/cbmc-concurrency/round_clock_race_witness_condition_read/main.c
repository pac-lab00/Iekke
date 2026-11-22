#include <pthread.h>
int top = 0;
int is_empty(void)
{
  if(top == 0)
    return 1;
  return 0;
}
void *writer(void *a)
{
  top = 1;
  return 0;
}
int main(void)
{
  pthread_t id;
  pthread_create(&id, 0, writer, 0);
  is_empty();
  return 0;
}
