






extern int __VERIFIER_nondet_int();
extern void abort(void);
void assume_abort_if_not(int cond) {
  if(!cond) {abort();}
}

#include<pthread.h>
#include<stdlib.h>
void *safe_malloc(size_t size) {
  void *p = malloc(size);
  if (p == 0) {
    abort();
  }
  return p;
}

#include<stdio.h>

struct s {
  int datum;
  struct s *next;
};

struct cache {
  struct s       *slots[3];
  pthread_mutex_t mutex[3];
} c;

struct s *new(int x) {
  struct s *p = safe_malloc(sizeof(struct s));
  p->datum = x;
  p->next = NULL;
  return p;
}

void list_add(struct s *node, struct s *list) {
  struct s *temp = list->next;
  list->next = node;
  node->next = temp;
}

void *t_fun(void *arg) {
  int i = __VERIFIER_nondet_int();
  assume_abort_if_not(0 <= i && i < 2);
  pthread_mutex_lock(&c.mutex[i+1]);
  list_add(new(3), c.slots[i]);
  pthread_mutex_unlock(&c.mutex[i+1]);
  return NULL;
}

int main () {
  for (int i = 0; i < 3; i++)
    pthread_mutex_init(&c.mutex[i], NULL);

  int j = __VERIFIER_nondet_int();
  assume_abort_if_not(0 <= j && j < 3);
  struct s *p;
  pthread_t t1;

  for (int k = 0; k < 3; k++) {
    c.slots[k] = new(1);
    list_add(new(2), c.slots[k]);
  }

  pthread_create(&t1, NULL, t_fun, NULL);

  pthread_mutex_lock(&c.mutex[j]);
  p = c.slots[j]->next; 
  pthread_mutex_unlock(&c.mutex[j]);
  return 0;
}
