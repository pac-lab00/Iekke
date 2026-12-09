#include <assert.h>
#include <string.h>
unsigned long nondet_ulong(void);
struct S
{
  char w[8];
  char big[200]; // 1600 bits: over the array-theory threshold
};
struct S s;
int main(void)
{
  s.big[5] = 7;
  unsigned long n = nondet_ulong();
  if(n > 8)
    n = 8;
  memset(s.w, 32, n);
  assert(n == 0 || s.w[0] == 32);
  assert(s.big[5] == 7);
  assert(s.big[5] == 8); // fails
  return 0;
}
