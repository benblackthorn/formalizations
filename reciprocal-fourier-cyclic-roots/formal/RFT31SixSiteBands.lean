module

public import RFT31SixSiteSizes

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.T39Six

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
variable {v : Valuation ℂ Γ} {I J K : Finset Site} {z : Site → ℂ} {u : ℂ}

/-- Eight designated nonzero gaps modulo thirteen. -/
abbrev hard : Finset Site := {1,3,4,5,8,9,10,12}

/-- Ten gaps used in the valuation comparison. -/
abbrev needed : Finset Site := {1,3,4,5,6,7,8,9,10,12}

theorem levels (h : v 2 < 1) (hu : u^3 = 1) (i : Site) :
    v (oddTarget u i) ≤ 1 ∧
    (i ∈ hard → 1 ≤ v (oddTarget u i)) ∧
    (i ∈ needed → v 2 ≤ v (oddTarget u i)) := by
  have h3 := threeUnit h
  have h6 := sixSize h
  have hN : v (-3) = 1 := (v.map_neg _).trans h3
  have hA : v (3*u) = 1 := by rw [map_mul, h3, colorUnit v hu, mul_one]
  have hB : v (3*u^2) = 1 := by rw [map_mul, h3, map_pow, colorUnit v hu, one_pow, mul_one]
  have h0 := twentyFourSmall h
  by_cases hi : i ∈ hard
  · have he : i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 12 :=
      (by decide : ∀ j : Site, j ∈ hard →
        j = 1 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 12) i hi
    have hv : v (oddTarget u i) = 1 := by
      rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact hA
      · exact hN
      · exact hN
      · exact h3
      · exact h3
      · exact hN
      · exact hN
      · exact hB
    rw [hv]
    exact ⟨le_rfl,fun _ => le_rfl,fun _ => h.le⟩
  by_cases hs : i ∈ needed
  · have he := (by decide : ∀ j : Site, j ∉ hard → j ∈ needed → j = 6 ∨ j = 7) i hi hs
    have hv : v (oddTarget u i) = v 2 := by rcases he with rfl|rfl <;> exact h6
    rw [hv]
    exact ⟨h.le,fun e => (hi e).elim,fun _ => le_rfl⟩
  refine ⟨?_,fun e => (hi e).elim,fun e => (hs e).elim⟩
  have he := (by decide : ∀ j : Site, j ∉ needed → j = 0 ∨ j = 2 ∨ j = 11) i hs
  have hz : v 0 ≤ 1 := by rw [map_zero]; exact zero_le_one
  rcases he with rfl|rfl|rfl
  · exact h0
  · exact hz
  · exact hz

end Legendre.Kary.Signed.Laurent.FourierNewton.T39Six
