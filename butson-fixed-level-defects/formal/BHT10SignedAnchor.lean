module

public import BHT10SignedRead
public import BHLinearDephase
public import BHP3OrderedDefects

public section

/-! At the original first row and first column of the signed H₅.
The comparison uses only the rational coordinate of this input. -/
open BHP3Rect Butson.LinearDephase
namespace BHT10.OrderTen.FiveCycle

variable {ξ : ℂ}

theorem first_kernel (hz : IsPrimitiveRoot ξ 5) :
    Numbered.rows (Rat.castHom ℂ) (signedH ξ) ⊓ anchored ℚ ((false,0) : Site) = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro Y hy
  have h : rationalRow ξ (fun i j => Y i j) := hy.1
  obtain ⟨R,C,e⟩ := strips hz h
  have hg : Y ∈ gauge Site ℚ := by
    refine ⟨fun i => R i.1 i.2, fun j => C j.1 j.2, ?_⟩
    apply Matrix.ext
    rintro ⟨s,a⟩ ⟨t,b⟩
    exact e s t a b
  have h₀ : Y ∈ gauge Site ℚ ⊓ anchored ℚ ((false,0) : Site) := ⟨hg,hy.2⟩
  rw [gauge_disjoint] at h₀
  exact h₀

theorem first_rational (hz : IsPrimitiveRoot ξ 5) :
    (Numbered.defects (signedH ξ) (false,0)).2 = 0 := by
  change Module.finrank ℚ ↥(Numbered.rows (Rat.castHom ℂ) (signedH ξ) ⊓
    anchored ℚ ((false,0) : Site)) = 0
  rw [first_kernel hz, finrank_bot]

end BHT10.OrderTen.FiveCycle
