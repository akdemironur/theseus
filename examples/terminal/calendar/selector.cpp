#include <boost/date_time/gregorian_calendar.hpp>
#include <boost/version.hpp>

static_assert(BOOST_VERSION == 109000);

struct Parts {
  using year_type = int;
  using month_type = int;
  using day_type = int;
};

bool client(int y) {
  return boost::date_time::gregorian_calendar_base<Parts, int>::is_leap_year(y);
}
