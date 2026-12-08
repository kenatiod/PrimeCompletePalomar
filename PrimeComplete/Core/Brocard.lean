/-
Copyright (c) 2026 Ken Clements. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import PrimeComplete.Core.PrimeComplete

@[expose] public section

/-!
# Erdős Problem 398, conditional on the terminal prime-complete pair bound

We do NOT assume the Brocard–Ramanujan conjecture or prove the terminal bound.
Instead, we prove that the explicit hypothesis that no prime-complete
consecutive product starts above 633555 implies the complete Brocard
classification. The reduction to a finite range and the finite calculation
are separate theorems.

See https://www.erdosproblems.com/398 and
https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/398.lean
-/

namespace PrimeComplete.Brocard

/-- A consecutive pair has precisely the primes up to some bound as its
prime divisors. This prime-divisor characterization is equivalent to the
usual definition of a prime-complete product. -/
def PairPrimeComplete (k : ℕ) : Prop :=
  IsPrimeComplete (k * (k + 1))

/-- The **unproved** terminal-pair hypothesis. This is a proposition, not
an axiom: the conditional results below explicitly accept its proof as
an argument. -/
def TerminalPairBound : Prop :=
  ∀ k : ℕ, 633555 < k → ¬ PairPrimeComplete k

/-- If a factorial is four times a consecutive pair, that pair is
prime-complete. The reason is that every prime up to `a` divides `a!`,
while four introduces no new prime factor to `k(k+1)` because the latter
is already even. -/
theorem factorial_pair_prime_complete {a k : ℕ}
    (ha : 4 ≤ a) (hfactor : a.factorial = 4 * (k * (k + 1))) :
    PairPrimeComplete k := by
  refine ⟨a, by omega, ?_⟩
  intro p hp
  constructor
  · intro hdiv
    apply (hp.dvd_factorial).mp
    rw [hfactor]
    exact dvd_mul_of_dvd_right hdiv 4
  · intro hpa
    have hdiv : p ∣ 4 * (k * (k + 1)) := by
      rw [← hfactor]
      exact (hp.dvd_factorial).mpr hpa
    rcases (hp.dvd_mul).mp hdiv with hfour | hpair
    · have htwoPow : p ∣ (2 : ℕ) ^ 2 := by
        simpa only [show (2 : ℕ) ^ 2 = 4 by norm_num] using hfour
      have htwo : p ∣ 2 := hp.dvd_of_dvd_pow htwoPow
      have hp2 : p = 2 := by
        have hp_le : p ≤ 2 := Nat.le_of_dvd (by norm_num) htwo
        exact Nat.le_antisymm hp_le hp.two_le
      subst p
      exact (Nat.even_mul_succ_self k).two_dvd
    · exact hpair

/-- Brocard's square must arise from a consecutive product:
`a! = 4k(k+1)` and `x = 2k+1`. -/
theorem brocard_to_consecutive_pair {a x : ℕ}
    (ha : 4 ≤ a) (h : a.factorial + 1 = x ^ 2) :
    ∃ k : ℕ, x = 2 * k + 1 ∧
      a.factorial = 4 * (k * (k + 1)) := by
  have hfour : 4 ∣ a.factorial := Nat.dvd_factorial (by norm_num) ha
  have htwo : 2 ∣ a.factorial :=
    dvd_trans (by norm_num : 2 ∣ 4) hfour
  have hxnot : ¬ 2 ∣ x := by
    intro heven
    have hsquare : 2 ∣ x ^ 2 := by
      rcases heven with ⟨z, hz⟩
      refine ⟨2 * z * z, ?_⟩
      rw [hz]
      ring
    have hnext : 2 ∣ a.factorial + 1 := by
      rw [h]
      exact hsquare
    rcases htwo with ⟨u, hu⟩
    rcases hnext with ⟨v, hv⟩
    omega
  have hxodd : x % 2 = 1 := by omega
  let k := x / 2
  have hx : x = 2 * k + 1 := by
    dsimp [k]
    omega
  refine ⟨k, hx, ?_⟩
  rw [hx] at h
  nlinarith

/-- Conditional conclusion: a Brocard solution cannot come from a
consecutive pair with starting value above 633555. -/
theorem brocard_pair_bounded (terminal : TerminalPairBound)
    {a x : ℕ} (ha : 4 ≤ a) (h : a.factorial + 1 = x ^ 2) :
    ∃ k : ℕ, k ≤ 633555 ∧ x = 2 * k + 1 ∧
      a.factorial = 4 * (k * (k + 1)) := by
  obtain ⟨k, hx, hfactor⟩ := brocard_to_consecutive_pair ha h
  have hcomplete : PairPrimeComplete k :=
    factorial_pair_prime_complete ha hfactor
  have hk : k ≤ 633555 := by
    by_contra hnot
    exact terminal k (by omega) hcomplete
  exact ⟨k, hk, hx, hfactor⟩

/-- Consequently the factorial index in any nontrivial Brocard solution
is at most 15. -/
theorem brocard_factorial_index_le_fifteen (terminal : TerminalPairBound)
    {a x : ℕ} (ha : 4 ≤ a) (h : a.factorial + 1 = x ^ 2) :
    a ≤ 15 := by
  obtain ⟨k, hk, _, hfactor⟩ := brocard_pair_bounded terminal ha h
  have hfbound : a.factorial ≤ 4 * (633555 * (633555 + 1)) := by
    rw [hfactor]
    gcongr
  by_contra hnot
  have ha16 : 16 ≤ a := by omega
  have h16 : (16 : ℕ).factorial ≤ a.factorial := Nat.factorial_le ha16
  norm_num at h16
  norm_num at hfbound
  omega

/-- Exact, finite audit for the factorial indices below 16. No search
beyond 15 is used. -/
theorem brocard_finite_audit :
    ∀ a : Fin 16,
      (a.val.factorial + 1).sqrt ^ 2 = a.val.factorial + 1 →
        a.val = 4 ∨ a.val = 5 ∨ a.val = 7 := by
  intro a h
  fin_cases a <;> norm_num at h <;> norm_num

/-- Erdős Problem #398, *conditional on* the explicitly supplied
terminal-pair hypothesis. This is the same mathematical set equality as
`Erdos398.erdos_398` in FormalConjectures, without importing its `sorry`. -/
theorem erdos_398_of_terminal (terminal : TerminalPairBound) :
    {a : ℕ | ∃ x : ℕ, a.factorial + 1 = x ^ 2} = {4, 5, 7} := by
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, h⟩
    have ha16 : a < 16 := by
      by_cases ha : 4 ≤ a
      · have hsmall := brocard_factorial_index_le_fifteen terminal ha h
        omega
      · omega
    have hsquare : (a.factorial + 1).sqrt ^ 2 = a.factorial + 1 :=
      (Nat.exists_mul_self' _).mp ⟨x, h.symm⟩
    exact brocard_finite_audit ⟨a, ha16⟩ hsquare
  · intro ha
    rcases ha with rfl | rfl | rfl
    · exact ⟨5, by norm_num⟩
    · exact ⟨11, by norm_num⟩
    · exact ⟨71, by norm_num⟩

end PrimeComplete.Brocard
