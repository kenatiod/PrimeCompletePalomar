# Prime-complete consecutive products and Brocard's equation

A self-contained Lean formalization led by Ken Clements, with substantial assistance from OpenAI ChatGPT and Anthropic Claude.
Adapted from [PrimeCompleteLean at d767ce3](https://github.com/kenatiod/PrimeCompleteLean/tree/d767ce3c34d247ff9c262c59f6be8f0c1b90cf70).
Apache-2.0. This is a draft for independent registration, not a registered result.

## Mathematics

An integer is prime-complete when its prime divisors are exactly a nonempty
initial segment of the primes. Neither 0 nor 1 qualifies. A141399 is the set
of positive k for which k(k+1) is prime-complete. This agrees with the
[OEIS definition](https://oeis.org/A141399): the prime divisors of a positive
consecutive product include 2, so a consecutive segment of prime divisors
must begin at 2. Its 28 known terms end at 633555. We prove their
membership in the sequence, but do **not** assert they exhaust the set.

For n >= 4, n!+1=x^2 forces x odd, so x=2k+1 and n!=4k(k+1).
The product k(k+1) is already even, and multiplication by 4 adds no prime
divisor. Consequently the factorial and consecutive product have the same
prime support, which is a nonempty initial segment of the primes.
The lesser of the two consecutive integers, k, is called the *start* of the pair and is necessarily positive. Since n <= n!, each solution index belongs to
a finite interval with upper endpoint 4k(k+1). Finiteness of A141399
therefore implies finiteness of the solution indices. The remaining
indices below 4 are a finite set.

If 633555 is the greatest start, then n! <= 4*633555*633556 < 16!,
so n <= 15. A finite exact check gives n=4,5,7 (x=5,11,71).
Exact equality of A141399 with the 28 known terms implies the same bound.

## Advertised results and their significance

The package makes four claims, compared independently against Challenge.lean:

1. `brocard_finite_of_A141399_finite`: if A141399 is finite, so is the set
   of natural factorial indices solving Brocard's equation. No terminal
   value or catalogue is required.
2. `erdos_398_of_A141399_greatest`: if 633555 is the greatest term of
   A141399, the factorial indices solving Brocard's equation are exactly
   4, 5 and 7. The membership of 633555 is now verified unconditionally.
3. `erdos_398_of_A141399_exact`: if A141399 equals the set of its 28 listed
   terms, the exact same Brocard classification follows. This is a
   corollary of the greatest-term implication, not an independent
   classification proof.
4. `A141399Known_subset`: every listed start belongs to A141399. Explicit
   factorizations of the 28 products are checked using ordinary Lean
   arithmetic; the prime support is then checked against the initial
   segment of the primes. This theorem is unconditional.

These implications provide a precise route from an OEIS conjecture to
Erdős Problem 398, distinguishing mere finiteness from exact classification.
The inclusion theorem alone does not establish exhaustiveness below the
bound. However, an independent exact-integer sieve checks every start
from 1 through 633555 inclusive and recovers exactly the 28 listed terms.
Run `python3 scripts/check-catalogue.py` to reproduce this unconditional
finite computation. It is a separate computational check, not a
Comparator-verified Lean theorem or a premise of the three implications.
Together with that finite classification, the greatest-term and exact-set
hypotheses are mathematically equivalent. The parent repository also has
[`Track0.finite_pair_catalogue`](https://github.com/kenatiod/PrimeCompleteLean/blob/d767ce3c34d247ff9c262c59f6be8f0c1b90cf70/PrimeComplete/Track0/Catalogue.lean),
a Lean-checked exhaustive finite classification using `native_decide`.
It is deliberately not imported into this standard-axioms-only package;
the Python audit is a separate reproducibility check, not a substitute
for a kernel-only exhaustiveness theorem.

## Evidence for the conjectures, and limits

The A141399 entry records Giovanni Resta's November 30, 2019 computation:
if a 29th term exists, it exceeds 2.29 × 10^25. This is cited as external
computational evidence, not reproduced or assumed in these proofs.
The parent PrimeCompleteLean repository includes a Lean-verified
bound for orders through 13 and conditional finiteness results based on
the x1z/xyz hypotheses. None of that machinery is imported here.
For order r, prime-completeness requires every one of the first r primes
to occur with positive exponent. Thus the product k(k+1) is divisible
by the r-th primorial P_r, so k(k+1) >= P_r. In the parent project's
notation, A118478(r) is the least positive start with P_r dividing the
product and A002072(r) is the greatest p_r-smooth consecutive start.
The strict inequality A118478(r) > A002072(r) excludes every
prime-complete pair of order r. If all orders through R have been
excluded or classified within the known catalogue, any additional term
must have order greater than R and product at least P_(R+1). These
order-by-order bounds are research context, not additional formal
claims of this package. The three implications have only their stated
A141399 hypotheses.
The unconditional Brocard problem and the termination of A141399 remain open.

For historical background on conditional finiteness, see Marius Overholt,
[The Diophantine Equation n! + 1 = m²](https://doi.org/10.1112/blms/25.2.104),
Bulletin of the London Mathematical Society 25 (1993), 104.
The elementary odd-square reduction is classical. The contribution here
is the formalized connection to prime-completeness and A141399, rather than
a claim to originate that reduction or to resolve Brocard's equation.

## Provenance and review

The prime-completeness research program, definitions, conjectures and
principal mathematical ideas originated predominantly with Ken Clements,
who directs the project and identified the finiteness implication.
ChatGPT and Claude have been essential collaborators over several months:
at Clements's direction they develop formalizations, computational
algorithms and code, construct proofs, seek refutations and test the
mathematical ideas, and assist with verification and exposition.
Claude Opus 5.5 drafted the finite-union Lean proof of
`brocard_finite_of_A141399_finite`, which Clements supplied to ChatGPT for
integration with minor edits. ChatGPT prepared the module-system port and
the standalone known-term membership proof. The initial Palomar metadata
incorrectly credited the finite-union proof to Clements; this revision
corrects the record.

Claude Opus 5.5 reviewed every file of the initial standalone package,
reported no mathematical or formal errors, and identified metadata and
exposition improvements, including the unconditional membership theorem.
In a second review of commit `a3e489d`, Claude confirmed the attribution,
all 28 explicit factorizations, the membership theorem and the correctness
of the finite catalogue script, which Claude reports running successfully.
Claude contributed a proof, so these are AI-assisted source reviews, not
independent referee reports. Neither review executed Lean or Comparator.
The author reviewed the mathematical source, verification configuration,
metadata and catalogue script in snapshot `f2b834d4`, and reports successful
local catalogue checking, Lean building and Comparator verification on a
separate Linux machine. That snapshot also passed GitHub CI (run 48181773822).
The subsequent editorial revision `d4a3914` also passed GitHub CI
(run 48326774594). Clements completed an AI-assisted author examination
with ChatGPT on December 9, 2026, covering the mathematical definitions,
Brocard reduction, finiteness and exact-classification implications,
catalogue membership versus exhaustiveness, statement and kernel checks,
axiomatic dependencies, mathematical contribution and authorship.
He supplied an alternative finiteness argument using a greatest-element
bound and resolved the points raised in follow-up questions. This is an
author self-assessment with AI assistance, not independent peer review
or accreditation. Final-snapshot CI and explicit maintainer authorization
are required before submission; no editorial acceptance is claimed.

## Statement and proof surface

Challenge.lean contains the independent definitions and four advertised
statements with deliberate proof holes. Solution.lean imports the complete
proof development and proves precisely the same statements. Comparator
also compares all four definitions used in the statements. No unproved
hypothesis is a global axiom, and the proofs use no native_decide or Pell
certificates. The foundational support API is included for reuse.

## Verification

Pinned Lean v4.35.0-rc2 and Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55 (from the
[Palomar starter](https://github.com/PalomarRegistry/PalomarTemplate/tree/2891de4c48955af824969a263d31b25e7a9a1406)).
On Linux with elan, Python 3, and bubblewrap installed:

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
python3 scripts/check-catalogue.py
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
