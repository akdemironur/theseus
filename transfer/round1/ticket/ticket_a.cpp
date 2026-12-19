#include "ticket.hpp"

int main() {
  Ticket pass;
  pass.exchange(13);
  pass.exchange(0);
  if (!pass.vacant()) return 21;
  pass.exchange(29);
  if (pass.vacant()) return 22;
  return 67;
}
