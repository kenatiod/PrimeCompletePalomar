/-
Copyright (c) 2026 Ken Clements. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import Mathlib

@[expose] public section

/-!
# Prime-complete consecutive products and Brocard's equation

Three conditional implications for Erdős Problem 398 and one unconditional
catalogue-membership theorem. Each hypothesis is an
explicit argument. Neither finiteness nor exact closure of A141399 is claimed.
The definitions are written out here for independent statement review.
The deliberate proof holes in this statement-only module are not proofs.
-/
namespace PrimeComplete

/-- Nonempty initial segment of prime support; neither 0 nor 1 qualifies. -/
def IsPrimeComplete (n : ℕ) : Prop :=
  ∃ b : ℕ, 2 ≤ b ∧ ∀ p : ℕ, p.Prime → (p ∣ n ↔ p ≤ b)

namespace Brocard

/-- Consecutive products with prime-complete support. -/
def PairPrimeComplete (k : ℕ) : Prop :=
  IsPrimeComplete (k * (k + 1))

end Brocard

namespace OEIS

/-- Positive starts of prime-complete consecutive products (OEIS A141399).
OEIS requires consecutive prime divisors of `k(k+1)`; since this product is
positive and even, that consecutive segment must begin at 2. -/
def A141399 : Set ℕ := {m | 0 < m ∧ Brocard.PairPrimeComplete m}

/-- The 28 known terms, not asserted to be exhaustive. -/
def A141399Known : Set ℕ :=
  {1, 2, 3, 5, 8, 9, 14, 15, 20, 24, 35, 80, 125, 224, 384, 440,
   539, 714, 1715, 2079, 2400, 3024, 4374, 9800, 12375, 123200,
   194480, 633555}

end OEIS
end PrimeComplete

namespace PrimeComplete.Palomar

open PrimeComplete.OEIS

/-- If A141399 is finite, there are finitely many natural factorial indices satisfying Brocard's equation. -/
theorem brocard_finite_of_A141399_finite (h : A141399.Finite) :
    {n : ℕ | ∃ x : ℕ, n.factorial + 1 = x ^ 2}.Finite := by
  sorry

/-- If 633555 is the greatest term of A141399, the only factorial indices satisfying Brocard's equation are 4, 5 and 7. -/
theorem erdos_398_of_A141399_greatest (h : IsGreatest A141399 633555) :
    {n : ℕ | ∃ x : ℕ, n.factorial + 1 = x ^ 2} = {4, 5, 7} := by
  sorry

/-- If A141399 consists exactly of the 28 known terms, the only factorial indices satisfying Brocard's equation are 4, 5 and 7. -/
theorem erdos_398_of_A141399_exact (h : A141399 = A141399Known) :
    {n : ℕ | ∃ x : ℕ, n.factorial + 1 = x ^ 2} = {4, 5, 7} := by
  sorry

/-- All 28 listed starts belong to A141399, without asserting exhaustiveness. -/
theorem A141399Known_subset : A141399Known ⊆ A141399 := by
  sorry

end PrimeComplete.Palomar
