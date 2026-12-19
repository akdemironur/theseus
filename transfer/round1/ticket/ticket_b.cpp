#include "ticket.hpp"

int main() {
  Ticket older;
  older.exchange(23);
  Ticket peer;
  peer.exchange(23);
  older.exchange(23);
  if (peer.vacant() || older.vacant()) return 35;
  return 79;
}
