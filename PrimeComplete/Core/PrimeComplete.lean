/-
Copyright (c) 2026 Ken Clements. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ken Clements (with ChatGPT)
-/
module

public import Mathlib

@[expose] public section

/-!
# Prime-complete natural numbers

A prime-complete integer has exactly a nonempty initial segment of the
primes as its prime divisors. In the OEIS convention used by our project,
neither 0 nor 1 is prime-complete. A055932 includes 1 in addition to the
prime-complete integers.

This foundational API uses Mathlib only: no Størmer theorem, conjectural
hypotheses, numerical certificates or OEIS-specific results.
-/

namespace PrimeComplete

/-- The prime divisors of a natural number form a nonempty initial segment
of the primes. The cutoff need not itself be prime. -/
def IsPrimeComplete (n : ℕ) : Prop :=
  ∃ b : ℕ, 2 ≤ b ∧ ∀ p : ℕ, p.Prime → (p ∣ n ↔ p ≤ b)

theorem isPrimeComplete_two_dvd {n : ℕ} (h : IsPrimeComplete n) : 2 ∣ n := by
  obtain ⟨b, hb, hs⟩ := h
  exact (hs 2 Nat.prime_two).mpr hb

theorem isPrimeComplete_ne_zero {n : ℕ} (h : IsPrimeComplete n) : n ≠ 0 := by
  rintro rfl
  obtain ⟨b, _, hs⟩ := h
  obtain ⟨p, hbp, hp⟩ := Nat.exists_infinite_primes (b + 1)
  have hle := (hs p hp).mp (by simp)
  omega

theorem isPrimeComplete_one_lt {n : ℕ} (h : IsPrimeComplete n) : 1 < n := by
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (isPrimeComplete_ne_zero h))
    (isPrimeComplete_two_dvd h)
  omega

@[simp] theorem not_isPrimeComplete_zero : ¬ IsPrimeComplete 0 :=
  fun h => isPrimeComplete_ne_zero h rfl

@[simp] theorem not_isPrimeComplete_one : ¬ IsPrimeComplete 1 := by
  intro h
  have := isPrimeComplete_one_lt h
  omega

/-- Equivalent downward-closed support formulation, with a nonempty support. -/
theorem isPrimeComplete_iff_downward (n : ℕ) :
    IsPrimeComplete n ↔
      2 ∣ n ∧ n ≠ 0 ∧
      ∀ p q : ℕ, p.Prime → q.Prime → q ∣ n → p ≤ q → p ∣ n := by
  constructor
  · intro h
    refine ⟨isPrimeComplete_two_dvd h, isPrimeComplete_ne_zero h, ?_⟩
    obtain ⟨b, _, hs⟩ := h
    intro p q hp hq hd hle
    exact (hs p hp).mpr (hle.trans ((hs q hq).mp hd))
  · rintro ⟨he, hn, hs⟩
    have hn1 : 1 < n := by
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) he
      omega
    have hne := Nat.nonempty_primeFactors.mpr hn1
    let q := n.primeFactors.max' hne
    have hqmem : q ∈ n.primeFactors := Finset.max'_mem _ hne
    have hq := Nat.prime_of_mem_primeFactors hqmem
    refine ⟨q, hq.two_le, ?_⟩
    intro p hp
    constructor
    · intro hd
      exact Finset.le_max' _ _ (hp.mem_primeFactors hd hn)
    · intro hle
      exact hs p q hp hq (Nat.dvd_of_mem_primeFactors hqmem) hle

/-- Prime-completeness depends only on prime divisors, not their exponents. -/
theorem isPrimeComplete_congr {m n : ℕ}
    (h : ∀ p : ℕ, p.Prime → (p ∣ m ↔ p ∣ n)) :
    IsPrimeComplete m ↔ IsPrimeComplete n := by
  constructor <;> rintro ⟨b, hb, hs⟩ <;> refine ⟨b, hb, ?_⟩
  · intro p hp
    exact (h p hp).symm.trans (hs p hp)
  · intro p hp
    exact (h p hp).trans (hs p hp)

theorem isPrimeComplete_factorial {n : ℕ} (hn : 2 ≤ n) :
    IsPrimeComplete n.factorial :=
  ⟨n, hn, fun _ hp => hp.dvd_factorial⟩

theorem isPrimeComplete_primorial {n : ℕ} (hn : 2 ≤ n) :
    IsPrimeComplete (_root_.primorial n) :=
  ⟨n, hn, fun _ hp => hp.dvd_primorial_iff⟩

/-- Multiplying by a number carrying no new prime divisors preserves
prime-completeness. -/
theorem isPrimeComplete_mul_iff {c n : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ c → p ∣ n) :
    IsPrimeComplete (c * n) ↔ IsPrimeComplete n := by
  apply isPrimeComplete_congr
  intro p hp
  rw [hp.dvd_mul]
  exact ⟨fun hd => hd.elim (h p hp) id, Or.inr⟩

end PrimeComplete
