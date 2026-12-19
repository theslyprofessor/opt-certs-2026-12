"""Compare the two human-readable tables with the Lean literals, using rationals."""
import csv
import re
from fractions import Fraction as Q
from pathlib import Path

HERE = Path(__file__).resolve().parent


def table(name):
    with (HERE / 'tables' / (name + '.tsv')).open() as src:
        return [[Q(s) for s in row] for row in list(csv.reader(src, delimiter='\t'))[1:]]


def lower(pars):
    a, w, v, lam, p0, q = (pars[i] for i in (2, 4, 6, 7, 10, 14))
    e = Q(1, 1760)
    factor = 1 / (1 - w - p0)
    discount = min(1 - e - v - a * factor - q, w / (factor - 1))
    off = a * (factor - 1)
    saved = discount * max(0, off - e)
    limit = (q * (q / 2 + e) + a**2 / 2 - saved) / (q - 2 * a)
    if discount < 0:
        return lam
    return min(lam, max(w, q / 2 + off + 2 * e, limit) + Q(11, 10**6))


def check():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    source = (HERE / 'proof' / 'LowTry1760Plan.lean').read_text()
    literals = re.findall(r'^def p(\d+) : Row := row (.+)$', source, re.M)
    groups = re.findall(r'^def g(\d+) : List Row := \[(.*?)\]$', source, re.M)
    bounds = re.findall(r'^def input(\d+) : Rat := \(([-0-9/]+)\)$', source, re.M)
    rows, schedule = table('rows'), table('schedule')
    assert len(groups) == len(schedule) == 40
    assert len(literals) == len(rows) == 279 and len(bounds) == 41
    scales = [1, 1] + [10**9] * 8 + [10**12] * 4 + [10**9] * 2 + [10**12] * 100
    tail = Q(583, 1000)
    rank = 3
    current = 0
    for b, record in enumerate(schedule):
        idx, n, k, cap, price, count, first, last, mass, prior, new = record
        assert b == idx and n == rank and k in (n, n + 1) and prior == 0
        assert first == current and last == first + count - 1 and cap == tail > 0
        assert bounds[b] == (str(b), str(cap)) and count.denominator == 1
        if b == 0:
            assert price == Q(721, 20000) > Q(36, 1000) and k == 4
        cumulative = Q(0)
        names = []
        for pos in range(int(count)):
            r = rows[current]
            assert r[:7] == [current, b, pos, cumulative, n, k, price]
            assert len(r) == 121 and cumulative <= 1 and r[7] > 0
            key, data = literals[current]
            assert key == str(current)
            values = [Q(x, scale) for x, scale in zip(map(int, re.findall(r'\d+', data)), scales, strict=True)]
            assert values == r[4:20] + r[21:] and lower(values) == r[20], current
            names.append('p' + key)
            cumulative += r[7]
            current += 1
        assert groups[b] == (str(b), ', '.join(names)) and cumulative == mass > 1
        rank = k
        tail = Q(564, 1000) - (rank - 3) * price
        assert tail == new
    assert current == 279 and rank == 14 and tail == Q(-12097, 10**7)
    assert bounds[-1] == ('40', str(tail))
    print('PASS 40 blocks, 279 rows and 27,900 root inputs agree with the Lean literals')
    print('PASS all block masses exceed 1, last tail bound', tail)


if __name__ == '__main__':
    check()

