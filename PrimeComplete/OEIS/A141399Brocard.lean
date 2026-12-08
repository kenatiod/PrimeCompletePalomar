module

public import PrimeComplete.OEIS.A141399Basic

@[expose] public section

/-!
# A141399 implies the Brocard–Ramanujan conjecture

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
for finiteness of the natural-number solutions of Brocard's equation. -/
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

end PrimeComplete.OEIS
