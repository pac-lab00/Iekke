#include <assert.h>
#include <stdlib.h>
#include <string.h>
unsigned long nondet_ulong(void);
struct S
{
  char w[8];
  char big[200]; // 1600 bits: over the array-theory threshold
};
int main(void)
{
  struct S *s = malloc(sizeof(struct S));
  if(!s)
    return 0;
  s->big[5] = 7;
  unsigned long n = nondet_ulong();
  if(n > 8)
    n = 8;
  memset(s->w, 32, n); // byte_update of the whole struct, symbolic size
  assert(n == 0 || s->w[0] == 32);
  assert(s->big[5] == 7);
  assert(n == 0); // fails
  return 0;
}
