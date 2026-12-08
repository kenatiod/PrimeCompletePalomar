/-
Copyright (c) 2026 Ken Clements. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import PrimeComplete.OEIS.A141399Brocard

public section

/-! Kernel-checkable proofs of the independently stated implications and catalogue membership. -/
namespace PrimeComplete.Palomar

open PrimeComplete.OEIS

theorem brocard_finite_of_A141399_finite (h : A141399.Finite) :
    {n : ℕ | ∃ x : ℕ, n.factorial + 1 = x ^ 2}.Finite :=
  PrimeComplete.OEIS.brocard_finite_of_A141399_finite h

theorem erdos_398_of_A141399_greatest (h : IsGreatest A141399 633555) :
    {n : ℕ | ∃ x : ℕ, n.factorial + 1 = x ^ 2} = {4, 5, 7} :=
  PrimeComplete.OEIS.erdos_398_of_A141399_greatest h

theorem erdos_398_of_A141399_exact (h : A141399 = A141399Known) :
    {n : ℕ | ∃ x : ℕ, n.factorial + 1 = x ^ 2} = {4, 5, 7} :=
  PrimeComplete.OEIS.erdos_398_of_A141399_exact h

theorem A141399Known_subset : A141399Known ⊆ A141399 :=
  PrimeComplete.OEIS.A141399Known_subset

end PrimeComplete.Palomar
