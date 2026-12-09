#include <assert.h>
typedef __typeof__(nullptr) nullptr_t;
int x;
int main(void)
{
  int *p = nullptr;
  nullptr_t q = nullptr;
  assert(p == nullptr);
  assert(!nullptr);
  assert(q == 0);
  p = &x;
  assert(p != nullptr);
  assert(sizeof(nullptr) == sizeof(void *));
  assert(p == nullptr); /* must fail */
  return 0;
}
