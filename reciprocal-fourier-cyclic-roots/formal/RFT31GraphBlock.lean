module

public import RFT31GraphJumps
public import RFT31GraphCorr

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus

variable {n : ℕ} [NeZero n] {ω : ℂ}

variable {x : ZMod n → ℂ} {b : ZMod n → ℤ}

/-- Restriction to a single level, extended by zero. -/
noncomputable abbrev sparse (x : ZMod n → ℂ) (b : ZMod n → ℤ) (c : ℤ) (j : ZMod n) :=
  if b j = c then x j else 0

omit [NeZero n] in
theorem sparse_torsion (hx : torsion x) (b : ZMod n → ℤ) (c : ℤ) (j : ZMod n) :
    sparse x b c j = 0 ∨ IsOfFinOrder (sparse x b c j) := by
  unfold sparse
  by_cases h : b j = c
  · rw [ite_eq_left h]
    exact Or.inr (hx j)
  · rw [ite_eq_right h]
    exact Or.inl rfl

theorem block_read (ω : ℂ) (x : ZMod n → ℂ) (b : ZMod n → ℤ) (c : ℤ) (k : ZMod n) :
    transform ω (sparse x b c) k = band b (coloured ω x k) c := by
  simp only [transform, sparse, band, coloured, Finset.sum_filter, mul_ite, mul_zero]

theorem active_read (hω : IsPrimitiveRoot ω n) (hx : torsion x) (hb : vanishing x b)
    (c : ℤ) (k : ZMod n) (hc : transform ω (sparse x b c) k ≠ 0) :
    transform ω x k = transform ω (sparse x b c) k := by
  rw [block_read] at hc ⊢
  change (∑ j, coloured ω x k j) = _
  rw [← band_total b, Finset.sum_eq_single c]
  · intro a _ hne
    by_contra ha
    exact hne (one_level hω hx hb k ha hc)
  · intro h
    exact False.elim (h (levels_mem hc))

theorem active_weights (hω : IsPrimitiveRoot ω n) (hx : torsion x) (hb : vanishing x b)
    (c : ℤ) (k : ZMod n) (hc : transform ω (sparse x b c) k ≠ 0) :
    energy ω (sparse x b c) k = profile ω x k := by
  rw [profile_eq hω hx]
  unfold energy
  rw [active_read hω hx hb c k hc]

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus
