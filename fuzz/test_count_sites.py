"""Source movement and bounded generation controls for count_sites."""
import re
import unittest

import count_sites as c


class Generated(unittest.TestCase):
    def cases(self):
        return [c.campaign.Case("search", *args) for args in c.campaign.BOUNDARIES["search"]]

    def test_examples(self):
        cases = self.cases()
        self.assertEqual([c.answer(x) for x in cases], [0, 2, 3, 0, 1, 1, 1, 1])
        self.assertEqual({x.shape for x in cases}, set(range(8)))
        self.assertEqual(len(set(map(c.client, cases))), len(cases))
        # The existing first-match target and the hit count differ on duplicates.
        self.assertNotEqual(cases[1].spec()["allowed"], [c.answer(cases[1])])

    def test_bad_domain(self):
        for args in [(-1, 0, 0), (8, 0, 0), (0, 256, 0), (0, 0, 125)]:
            with self.assertRaises(ValueError):
                c.client(c.campaign.Case("search", *args))

    def test_positions(self):
        text = (c.ROOT / c.COUNT).read_text()
        seen = set()
        for case in self.cases():
            changed = c.shifted(text, case)
            self.assertNotEqual(changed, text)
            self.assertEqual(changed.split(), text.split())
            seen.add(c.digest(changed))
        self.assertEqual(len(seen), 8)
        with self.assertRaisesRegex(ValueError, "unrecognized"):
            c.shifted(text.replace("if (*it", "if (key"), self.cases()[1])

    def test_shrink(self):
        total = 0
        for parent in self.cases():
            rows = parent.candidates()
            self.assertTrue(rows)
            for item in rows:
                total += 1
                self.assertEqual(item.shape, parent.shape)
                self.assertLess((item.n, item.k), (parent.n, parent.k))
                spec = item.spec()
                lo, hi = spec["first"], spec["last"]
                self.assertTrue(0 <= lo <= hi <= len(spec["inputs"]))
                self.assertLessEqual(c.answer(item), hi - lo)
                text = c.client(item)
                self.assertEqual(re.findall(r"xs \+ (\d+)", text), [str(lo), str(hi)])
                self.assertEqual(text.count("bounded::Position<"), 2 if item.library().cursor else 0)
        self.assertEqual(total, 65)


if __name__ == "__main__":
    unittest.main(verbosity=2)
