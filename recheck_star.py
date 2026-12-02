"""Independent integer replay of the supplied Meissel records using Python integers."""

from array import array
from bisect import bisect_right
from functools import lru_cache
from itertools import accumulate
import json
from math import isqrt
from pathlib import Path


def verify(path):
    header, *rows = path.read_text(encoding="ascii").splitlines()
    tag, *fields = header.split()
    n, base, rank_limit, top_cutoff, quantum, rough_upper = map(int, fields)
    assert (tag, n, base, rank_limit, top_cutoff, quantum) == (
        "MERTENS_PI_STAR_V1", 10**12, 4_000_000, 1_000_000, 168, 1)
    live = bytearray([1]) * (base + 1)
    live[:2] = bytes(2)
    for p in range(2, isqrt(base) + 1):
        if live[p]:
            live[p*p::p] = bytes((base-p*p)//p+1)
    ranks = array("I", accumulate(live))
    primes = [p for p in range(2, rank_limit + 1) if live[p]]
    cubes = [p**3 for p in primes]
    # Small finite tables and the six-prime period bound the cost of inclusion-exclusion.
    small = 65535
    survivors = bytearray([1]) * (small + 1)
    survivors[0] = 0
    partial = [array("I", accumulate(survivors))]
    for p in primes[:top_cutoff]:
        survivors[p::p] = bytes(small//p)
        partial.append(array("I", accumulate(survivors)))

    @lru_cache(maxsize=32768)
    def phi(x, a):
        if x <= small:
            return partial[a][x]
        if a == 6:
            periods, remainder = divmod(x, 30030)
            return periods * partial[6][30030] + partial[6][remainder]
        if x <= base and primes[a]**2 > x:
            return 1 + ranks[x] - a
        return phi(x, a-1) - phi(x//primes[a-1], a-1)

    leaves = {}
    terms = 0
    for line in rows:
        x, a, phi_lower, pi_lower = map(int, line.split())
        assert base < x <= n//1009 and x not in leaves
        assert a == bisect_right(cubes, x) and x//primes[a] <= rank_limit
        assert 0 <= phi_lower <= phi(x, a)
        b = ranks[isqrt(x)]
        pairs = sum(ranks[x//primes[i]]-i for i in range(a, b))
        assert 0 <= pi_lower <= phi_lower+a-1-pairs
        leaves[x] = pi_lower
        terms += b-a

    assert phi(n, top_cutoff) <= rough_upper
    pairs = triples = 0
    for i in range(top_cutoff, ranks[isqrt(n)]):
        q = n//primes[i]
        lower = leaves.pop(q) if q > base else ranks[q]
        pairs += lower-i
        triples += sum(ranks[q//primes[j]] - j for j in range(i, ranks[isqrt(q)]))
    assert not leaves
    upper = rough_upper + top_cutoff - 1 - pairs - triples
    assert upper <= 37_607_937_441
    return dict(nodes=len(rows), local_pair_terms=terms, rough_upper=rough_upper,
                top_pairs_lower=pairs, top_triples_lower=triples, pi_upper=upper,
                slack=37_607_937_441-upper)


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    result = verify(here / "pro/star/pi_A_star_certificate.tsv")
    output = json.dumps(result, indent=2) + "\n"
    (here / "star-independent.json").write_text(output, encoding="utf-8")
    print(output)
