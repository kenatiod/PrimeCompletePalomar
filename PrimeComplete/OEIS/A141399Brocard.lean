/-
Copyright (c) 2026 Ken Clements. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import PrimeComplete.OEIS.A141399Basic

@[expose] public section

/-!
# Conditional implications from A141399 to Brocard's equation

This module and its transitive project-local imports use only Mathlib.
Neither the terminal bound nor the exact catalogue is asserted unconditionally.
-/
namespace PrimeComplete.OEIS

/-- A141399 consists of positive starts of prime-complete consecutive products. -/
theorem mem_A141399_iff {k : ℕ} :
    k ∈ A141399 ↔ 0 < k ∧ IsPrimeComplete (k * (k + 1)) := Iff.rfl

/-- The greatest-term hypothesis implies the terminal-pair bound. -/
theorem terminalPairBound_of_A141399_greatest
    (h : IsGreatest A141399 633555) : Brocard.TerminalPairBound := by
  intro k hk hpc
  have hm : k ∈ A141399 := ⟨by omega, hpc⟩
  exact (not_lt_of_ge (h.2 hm)) hk

/-- The Brocard–Ramanujan classification follows from the greatest term
of A141399, with no assumption of a specific cardinality. -/
theorem erdos_398_of_A141399_greatest
    (h : IsGreatest A141399 633555) :
    {n : ℕ | ∃ x : ℕ, n.factorial + 1 = x ^ 2} = {4, 5, 7} :=
  Brocard.erdos_398_of_terminal (terminalPairBound_of_A141399_greatest h)

/-- The 28 currently known starts. This is a definition, not a claim
that the entire sequence has been classified. -/
def A141399Known : Set ℕ :=
  {1, 2, 3, 5, 8, 9, 14, 15, 20, 24, 35, 80, 125, 224, 384, 440,
   539, 714, 1715, 2079, 2400, 3024, 4374, 9800, 12375, 123200,
   194480, 633555}

theorem A141399Known_greatest : IsGreatest A141399Known 633555 := by
  refine ⟨?_, ?_⟩
  · simp [A141399Known]
  · intro k hk
    simp only [A141399Known, Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    omega

/-- Exact closure at the 28 known starts is sufficient for Erdős #398.
The hypothesis remains an explicit open conjecture. -/
theorem erdos_398_of_A141399_exact (h : A141399 = A141399Known) :
    {n : ℕ | ∃ x : ℕ, n.factorial + 1 = x ^ 2} = {4, 5, 7} :=
  erdos_398_of_A141399_greatest (h.symm ▸ A141399Known_greatest)

/-- Finiteness of A141399, without a specified terminal term, suffices
for finiteness of the natural-number solutions of Brocard's equation.
The finite-union Lean proof was drafted by Claude Opus 5.5 (Anthropic)
and supplied by Ken Clements, with minor edits during integration. -/
theorem brocard_finite_of_A141399_finite (h : A141399.Finite) :
    {n : ℕ | ∃ x : ℕ, n.factorial + 1 = x ^ 2}.Finite := by
  refine ((Set.finite_Iio 4).union
    (h.biUnion fun k _ => Set.finite_Iic (4 * (k * (k + 1))))).subset ?_
  rintro n ⟨x, hx⟩
  by_cases hn : n < 4
  · exact Or.inl hn
  · right
    obtain ⟨k, -, hk⟩ := Brocard.brocard_to_consecutive_pair (by omega) hx
    have hpc := Brocard.factorial_pair_prime_complete (by omega) hk
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | h0
      · exact absurd (by simpa using hk) (Nat.factorial_ne_zero n)
      · exact h0
    refine Set.mem_biUnion ⟨hk0, ?_⟩ ?_
    · exact hpc
    · show n ≤ 4 * (k * (k + 1))
      rw [← hk]; exact Nat.self_le_factorial n

/-- The primes at most 19 are exactly the eight listed small primes. -/
private theorem prime_le_nineteen {p : ℕ} (hp : p.Prime) (h : p ≤ 19) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
  interval_cases p <;> norm_num at *

/-- Every listed term is prime-complete. Each explicit factorization is
checked by ordinary kernel-verified arithmetic, followed by a prime-support
argument using the complete list of primes at most 19. No absence of other
terms is claimed. -/
theorem A141399Known_subset : A141399Known ⊆ A141399 := by
  intro k hk
  simp only [A141399Known, Set.mem_insert_iff, Set.mem_singleton_iff] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine mem_A141399_iff.mpr ⟨by norm_num, 2, by norm_num, ?_⟩
    intro p hp
    rw [show (1 : ℕ) * (1 + 1) = 2 by norm_num]
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2)]
    have hs : p ≤ 19 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 :=
      fun h => prime_le_nineteen hp h
    omega
  · refine mem_A141399_iff.mpr ⟨by norm_num, 3, by norm_num, ?_⟩
    intro p hp
    rw [show (2 : ℕ) * (2 + 1) = 2 * 3 by norm_num]
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3)]
    have hs : p ≤ 19 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 :=
      fun h => prime_le_nineteen hp h
    omega
  · refine mem_A141399_iff.mpr ⟨by norm_num, 3, by norm_num, ?_⟩
    intro p hp
    rw [show (3 : ℕ) * (3 + 1) = 2 * 2 * 3 by norm_num]
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3)]
    have hs : p ≤ 19 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 :=
      fun h => prime_le_nineteen hp h
    omega
  · refine mem_A141399_iff.mpr ⟨by norm_num, 5, by norm_num, ?_⟩
    intro p hp
    rw [show (5 : ℕ) * (5 + 1) = 2 * 3 * 5 by norm_num]
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)]
    have hs : p ≤ 19 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 :=
      fun h => prime_le_nineteen hp h
    omega
  · refine mem_A141399_iff.mpr ⟨by norm_num, 3, by norm_num, ?_⟩
    intro p hp
    rw [show (8 : ℕ) * (8 + 1) = 2 * 2 * 2 * 3 * 3 by norm_num]
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3)]
    have hs : p ≤ 19 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 :=
      fun h => prime_le_nineteen hp h
    omega
  · refine mem_A141399_iff.mpr ⟨by norm_num, 5, by norm_num, ?_⟩
    intro p hp
    rw [show (9 : ℕ) * (9 + 1) = 2 * 3 * 3 * 5 by norm_num]
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)]
    have hs : p ≤ 19 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 :=
      fun h => prime_le_nineteen hp h
    omega
  · refine mem_A141399_iff.mpr ⟨by norm_num, 7, by norm_num, ?_⟩
    intro p hp
    rw [show (14 : ℕ) * (14 + 1) = 2 * 3 * 5 * 7 by norm_num]
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7)]
    have hs : p ≤ 19 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 :=
      fun h => prime_le_nineteen hp h
    omega
  · refine mem_A141399_iff.mpr ⟨by norm_num, 5, by norm_num, ?_⟩
    intro p hp
    rw [show (15 : ℕ) * (15 + 1) = 2 * 2 * 2 * 2 * 3 * 5 by norm_num]
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)]
    have hs : p ≤ 19 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 :=
      fun h => prime_le_nineteen hp h
    omega
  · refine mem_A141399_iff.mpr ⟨by norm_num, 7, by norm_num, ?_⟩
    intro p hp
    rw [show (20 : ℕ) * (20 + 1) = 2 * 2 * 3 * 5 * 7 by norm_num]
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7)]
    have hs : p ≤ 19 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 :=
      fun h => prime_le_nineteen hp h
    omega
  · refine mem_A141399_iff.mpr ⟨by norm_num, 5, by norm_num, ?_⟩
    intro p hp
    rw [show (24 : ℕ) * (24 + 1) = 2 * 2 * 2 * 3 * 5 * 5 by norm_num]
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)]
    have hs : p ≤ 19 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 :=
      fun h => prime_le_nineteen hp h
    omega
  · refine mem_A141399_iff.mpr ⟨by norm_num, 7, by norm_num, ?_⟩
    intro p hp
    rw [show (35 : ℕ) * (35 + 1) = 2 * 2 * 3 * 3 * 5 * 7 by norm_num]
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7)]
    have hs : p ≤ 19 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 :=
      fun h => prime_le_nineteen hp h
    omega
  · refine mem_A141399_iff.mpr ⟨by norm_num, 5, by norm_num, ?_⟩
    intro p hp
    rw [show (80 : ℕ) * (80 + 1) = 2 * 2 * 2 * 2 * 3 * 3 * 3 * 3 * 5 by norm_num]
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5)]
    have hs : p ≤ 19 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 :=
      fun h => prime_le_nineteen hp h
    omega
  · refine mem_A141399_iff.mpr ⟨by norm_num, 7, by norm_num, ?_⟩
    intro p hp
    rw [show (125 : ℕ) * (125 + 1) = 2 * 3 * 3 * 5 * 5 * 5 * 7 by norm_num]
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7)]
    have hs : p ≤ 19 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 :=
      fun h => prime_le_nineteen hp h
    omega
  · refine mem_A141399_iff.mpr ⟨by norm_num, 7, by norm_num, ?_⟩
    intro p hp
    rw [show (224 : ℕ) * (224 + 1) = 2 * 2 * 2 * 2 * 2 * 3 * 3 * 5 * 5 * 7 by norm_num]
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7)]
    have hs : p ≤ 19 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 :=
      fun h => prime_le_nineteen hp h
    omega
  · refine mem_A141399_iff.mpr ⟨by norm_num, 11, by norm_num, ?_⟩
    intro p hp
    rw [show (384 : ℕ) * (384 + 1) = 2 * 2 * 2 * 2 * 2 * 2 * 2 * 3 * 5 * 7 * 11 by norm_num]
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11)]
    have hs : p ≤ 19 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 :=
      fun h => prime_le_nineteen hp h
    omega
  · refine mem_A141399_iff.mpr ⟨by norm_num, 11, by norm_num, ?_⟩
    intro p hp
    rw [show (440 : ℕ) * (440 + 1) = 2 * 2 * 2 * 3 * 3 * 5 * 7 * 7 * 11 by norm_num]
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11)]
    have hs : p ≤ 19 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 :=
      fun h => prime_le_nineteen hp h
    omega
  · refine mem_A141399_iff.mpr ⟨by norm_num, 11, by norm_num, ?_⟩
    intro p hp
    rw [show (539 : ℕ) * (539 + 1) = 2 * 2 * 3 * 3 * 3 * 5 * 7 * 7 * 11 by norm_num]
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11)]
    have hs : p ≤ 19 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 :=
      fun h => prime_le_nineteen hp h
    omega
  · refine mem_A141399_iff.mpr ⟨by norm_num, 17, by norm_num, ?_⟩
    intro p hp
    rw [show (714 : ℕ) * (714 + 1) = 2 * 3 * 5 * 7 * 11 * 13 * 17 by norm_num]
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17)]
    have hs : p ≤ 19 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 :=
      fun h => prime_le_nineteen hp h
    omega
  · refine mem_A141399_iff.mpr ⟨by norm_num, 13, by norm_num, ?_⟩
    intro p hp
    rw [show (1715 : ℕ) * (1715 + 1) = 2 * 2 * 3 * 5 * 7 * 7 * 7 * 11 * 13 by norm_num]
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13)]
    have hs : p ≤ 19 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 :=
      fun h => prime_le_nineteen hp h
    omega
  · refine mem_A141399_iff.mpr ⟨by norm_num, 13, by norm_num, ?_⟩
    intro p hp
    rw [show (2079 : ℕ) * (2079 + 1) = 2 * 2 * 2 * 2 * 2 * 3 * 3 * 3 * 5 * 7 * 11 * 13 by norm_num]
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13)]
    have hs : p ≤ 19 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 :=
      fun h => prime_le_nineteen hp h
    omega
  · refine mem_A141399_iff.mpr ⟨by norm_num, 7, by norm_num, ?_⟩
    intro p hp
    rw [show (2400 : ℕ) * (2400 + 1) = 2 * 2 * 2 * 2 * 2 * 3 * 5 * 5 * 7 * 7 * 7 * 7 by norm_num]
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7)]
    have hs : p ≤ 19 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 :=
      fun h => prime_le_nineteen hp h
    omega
  · refine mem_A141399_iff.mpr ⟨by norm_num, 11, by norm_num, ?_⟩
    intro p hp
    rw [show (3024 : ℕ) * (3024 + 1) = 2 * 2 * 2 * 2 * 3 * 3 * 3 * 5 * 5 * 7 * 11 * 11 by norm_num]
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11)]
    have hs : p ≤ 19 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 :=
      fun h => prime_le_nineteen hp h
    omega
  · refine mem_A141399_iff.mpr ⟨by norm_num, 7, by norm_num, ?_⟩
    intro p hp
    rw [show (4374 : ℕ) * (4374 + 1) = 2 * 3 * 3 * 3 * 3 * 3 * 3 * 3 * 5 * 5 * 5 * 5 * 7 by norm_num]
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7)]
    have hs : p ≤ 19 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 :=
      fun h => prime_le_nineteen hp h
    omega
  · refine mem_A141399_iff.mpr ⟨by norm_num, 11, by norm_num, ?_⟩
    intro p hp
    rw [show (9800 : ℕ) * (9800 + 1) = 2 * 2 * 2 * 3 * 3 * 3 * 3 * 5 * 5 * 7 * 7 * 11 * 11 by norm_num]
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11)]
    have hs : p ≤ 19 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 :=
      fun h => prime_le_nineteen hp h
    omega
  · refine mem_A141399_iff.mpr ⟨by norm_num, 17, by norm_num, ?_⟩
    intro p hp
    rw [show (12375 : ℕ) * (12375 + 1) = 2 * 2 * 2 * 3 * 3 * 5 * 5 * 5 * 7 * 11 * 13 * 17 by norm_num]
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17)]
    have hs : p ≤ 19 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 :=
      fun h => prime_le_nineteen hp h
    omega
  · refine mem_A141399_iff.mpr ⟨by norm_num, 13, by norm_num, ?_⟩
    intro p hp
    rw [show (123200 : ℕ) * (123200 + 1) = 2 * 2 * 2 * 2 * 2 * 2 * 3 * 3 * 3 * 3 * 3 * 3 * 5 * 5 * 7 * 11 * 13 * 13 by norm_num]
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13)]
    have hs : p ≤ 19 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 :=
      fun h => prime_le_nineteen hp h
    omega
  · refine mem_A141399_iff.mpr ⟨by norm_num, 17, by norm_num, ?_⟩
    intro p hp
    rw [show (194480 : ℕ) * (194480 + 1) = 2 * 2 * 2 * 2 * 3 * 3 * 3 * 3 * 5 * 7 * 7 * 7 * 7 * 11 * 13 * 17 by norm_num]
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17)]
    have hs : p ≤ 19 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 :=
      fun h => prime_le_nineteen hp h
    omega
  · refine mem_A141399_iff.mpr ⟨by norm_num, 19, by norm_num, ?_⟩
    intro p hp
    rw [show (633555 : ℕ) * (633555 + 1) = 2 * 2 * 3 * 3 * 3 * 5 * 7 * 11 * 11 * 11 * 13 * 17 * 19 * 19 by norm_num]
    simp only [hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 3),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 5),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 7),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 11),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 13),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17),
      Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 19)]
    have hs : p ≤ 19 → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 :=
      fun h => prime_le_nineteen hp h
    omega


end PrimeComplete.OEIS
