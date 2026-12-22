"""Focused static checks for the separate active Combined price."""
from copy import deepcopy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import scope as s


class Review(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = s.load(s.HERE/'scope.json',s.PLAN)
        cls.result = s.report(cls.data, True)

    def test_partition(self):
        prices = self.result['counts']
        def tokens(group):
            return prices[group]['unmarkedLean']['tokens']
        self.assertEqual(tokens('current.proof')-tokens('previous.proof'),
                         tokens('addedProof')-tokens('retiredProof'))
        self.assertEqual(tokens('addedProof'),self.result['reviewed']['total'])
        self.assertEqual(len(self.result['externalImports']),13)
        self.assertIsNone(self.result['pairPrice'])
        self.assertIn(s.I+'Combined.lean',self.result['groups']['current.all'])
        self.assertNotIn(s.I+'Combined.lean',self.result['groups']['current.proof'])

    def test_old_anchor(self):
        row = deepcopy(self.result['row'])
        row['evidence']['outcome'][0] = s.I+'Combined.lean#InvokeCases.CombinedAB.outcome'
        with self.assertRaisesRegex(ValueError,'worker anchor'):
            s.anchors(row)

    def test_missing_helper_or_end_line(self):
        _,_,meter = s.c.readers()
        for reason, change in (('scope partition',lambda d:d.pop(s.DERIVED+'DerivedShape.lean')),
                               ('unassigned lines',lambda d:d.update({s.I+'ScopeCombined.lean':'10:p'}))):
            bad = deepcopy(self.data)
            change(bad['lines'])
            with self.assertRaisesRegex(ValueError,reason):
                s.reviewed(bad,self.result['files'],meter)

    def test_wrong_native_inventory(self):
        with self.assertRaisesRegex(ValueError,'pair inventory'):
            s.translations({'x':['pair/x.lean']}, s.HERE, {})


if __name__ == '__main__':
    unittest.main()
