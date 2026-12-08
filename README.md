# Prime-complete consecutive products and Brocard's equation

A self-contained Lean formalization by Ken Clements with AI assistance.
Adapted from [PrimeCompleteLean at d767ce3](https://github.com/kenatiod/PrimeCompleteLean/tree/d767ce3c34d247ff9c262c59f6be8f0c1b90cf70).
Apache-2.0. This is a draft for independent registration, not a registered result.

## Mathematics

An integer is prime-complete when its prime divisors are exactly a nonempty
initial segment of the primes. Neither 0 nor 1 qualifies. A141399 is the set
of positive k for which k(k+1) is prime-complete. Its 28 known terms end
at 633555. We do **not** assert they exhaust the set.

For n >= 4, n!+1=x^2 forces x odd, so x=2k+1 and n!=4k(k+1).
The product k(k+1) is already even, and multiplication by 4 adds no prime
divisor. Consequently the factorial and consecutive product have the same
prime support, which is a nonempty initial segment of the primes.
The start k is positive. Since n <= n!, each solution index belongs to
a finite interval with upper endpoint 4k(k+1). Finiteness of A141399
therefore implies finiteness of the solution indices. The remaining
indices below 4 are a finite set.

If 633555 is the greatest start, then n! <= 4*633555*633556 < 16!,
so n <= 15. A finite exact check gives n=4,5,7 (x=5,11,71).
Exact equality of A141399 with the 28 known terms implies the same bound.

## Statement and proof surface

Challenge.lean contains the independent definitions and three advertised
statements with deliberate proof holes. Solution.lean imports the complete
proof development and proves precisely the same statements. Comparator
also compares all four definitions used in the statements. No unproved
hypothesis is a global axiom, and the proof uses no native_decide or Pell
certificates. The foundational support API is included for reuse.

## Verification

Pinned Lean v4.35.0-rc2 and Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55 (from the
[Palomar starter](https://github.com/PalomarRegistry/PalomarTemplate/tree/2891de4c48955af824969a263d31b25e7a9a1406)).
On Linux with elan, Python 3, and bubblewrap installed:

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
bash scripts/verify-comparator.sh
```

The Challenge warnings are intentional. The Solution must pass Comparator,
including independent kernel checks, using only propext, Classical.choice,
and Quot.sound. No registration or external verification is claimed until
the respective checks have actually passed.

For submission see https://submit.palomar-registry.org/ and
https://palomar-registry.org/how-to-submit. The responsible maintainer
reviews the exact snapshot, metadata and authorization, then submits
the separate public repository and its full commit SHA.
