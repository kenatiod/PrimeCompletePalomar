module

public import PrimeComplete.Core.Brocard

@[expose] public section

/-! Shared OEIS set, independent of both conjectures and production data. -/
namespace PrimeComplete.OEIS

/-- Positive starts whose consecutive product is prime-complete. -/
def A141399 : Set ℕ := {m | 0 < m ∧ Brocard.PairPrimeComplete m}

theorem A141399_nonempty : A141399.Nonempty := by
  refine ⟨1, by decide, 2, by decide, ?_⟩
  intro p hp
  change p ∣ (2 : ℕ) ↔ p ≤ 2
  constructor
  · exact Nat.le_of_dvd (by decide : 0 < (2 : ℕ))
  · intro h
    have he : p = 2 := le_antisymm h hp.two_le
    subst p
    exact dvd_refl 2

end PrimeComplete.OEIS
