module

public import ConductorDescent.Applications.BandSpectrum
public import ConductorDescent.Applications.CoverComplement

/-!
# Lengths of the extreme levels

A third occupied height leaves room for at most twenty sites
at either end. Every nonempty level has at least four sites,
and each length is zero or four modulo five.
-/

public section

namespace ConductorDescent.HeightFactors

open Motion Crossings

open ThinProducts

variable {U : Heights} {a b c : ℤ} {w : ℕ}

private theorem separate (U : Heights) {a b : ℤ} (h : a ≠ b) :
    Disjoint (sites U a) (sites U b) := by
  rw [Finset.disjoint_left]
  exact fun _ hx hy =>
    h ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)

theorem level_length (h : RowCounts U)
    (ha : ∃ i, U i = a) (hb : ∃ i, U i = b) (hc : ∃ i, U i = c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Length (sites U a).card := by
  have ht := Finset.card_le_univ (sites U a ∪ (sites U b ∪ sites U c))
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr
    ⟨separate U hab, separate U hac⟩),
    Finset.card_union_of_disjoint (separate U hbc), ZMod.card] at ht
  have h₁ := proper h ha hb hab
  have h₂ := proper h hb hc hbc
  have h₃ := proper h hc ha (Ne.symm hac)
  unfold BlockSize at h₁ h₂ h₃
  unfold Length
  omega

theorem Band.three (h : Band U a w)
    (hz : ∃ i, U i = 0) (ho : 0 < (oddSites U).card) (hp : ¬Unsplit 4 U) :
    ∃ i, a < U i ∧ U i < a + w := by
  by_contra! hn
  have he (i) : U i = a ∨ U i = a + w := by
    have := hn i
    have := h.limits i
    omega
  obtain ⟨j, hj⟩ := hz
  obtain ⟨k, hk⟩ := Finset.card_pos.mp ho
  have ho' := Int.odd_iff.mp (odd_mem.mp hk)
  have := he j
  have := he (Multiplicative.ofAdd k)
  apply hp
  intro i l hi
  have := he i
  have := he l
  omega

theorem Band.lengths (h : Band U a w) (hc : RowCounts U)
    (hi : ∃ i, a < U i ∧ U i < a + w) :
    Length (sites U a).card ∧ Length (sites U (a + w)).card := by
  obtain ⟨i, hl, hh⟩ := hi
  have hm : ∃ j, U j = U i := ⟨i, rfl⟩
  exact ⟨level_length hc h.low h.high hm (by omega) (by omega) (by omega),
    level_length hc h.high h.low hm (by omega) (by omega) (by omega)⟩

end ConductorDescent.HeightFactors
