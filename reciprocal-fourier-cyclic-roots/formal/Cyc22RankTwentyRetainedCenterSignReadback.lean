module

public import Cyc22RankTwentyCenteredMaskPaleyCoset
public import Cyc22RankTwentyRetainedCenterConvolution

public section

/-!
The original rank-twenty w=0 sign word, on all eleven keys.
Once the original five-key negative mask has the geometric
moments, its shifted fifth-power fibre identifies the same signs
as δ₀+εχ, now over ℂ. Faithfulness is used only for integer ±1.
The original center m_1 retains positive sign, not zero.

No assertion of moment existence, spectral normalization for
an actual plane, rank obstruction, scan, data, or build.
-/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

/-- The exact finite-field moment hypothesis left to discharge
from the actual rank-two output residue plane. -/
@[expose] def C22Rank20DisjointMinusMaskGeometric (T : Finset (ZMod 11)) : Prop :=
  let m := c22Rank20DisjointSignMoment (c22Rank20DisjointMinusWord T)
  m 2 = (m 1)^2 ∧ m 3 = (m 1)^3 ∧ m 4 = (m 1)^4

theorem c22Rank20_originalMinusMask_retainedCenter_sign_readback
    (T : Finset (ZMod 11)) (hCard : T.card = 5) (hGeom : C22Rank20DisjointMinusMaskGeometric T) :
    let theta := c22Rank20DisjointSignMoment (c22Rank20DisjointMinusWord T) 1
    ∃ eps : ℂ, eps^2 = 1 ∧ ∀ x : ZMod 11,
      c22Rank20RetainedCenterSign eps (x-theta) = if x ∈ T then (-1 : ℂ) else 1 := by
  classical
  intro theta
  let U := T.image (fun x => x-theta)
  obtain ⟨t,ht,hFibre,hSquare,_hShift,_hCenter⟩ :=
    c22Rank20_disjointMinusWord_translated_is_square_coset T hCard hGeom
  have hTS : c22R3QuadraticSign t = 1 ∨ c22R3QuadraticSign t = -1 :=
    c22_r3_quadraticSign_values_of_ne_zero t ht
  have hMove (x : ZMod 11) : x ∈ T ↔ x-theta ∈ U := by
    constructor
    · intro h
      exact Finset.mem_image.mpr ⟨x,h,rfl⟩
    · intro h
      obtain ⟨y,hy,hEq⟩ := Finset.mem_image.mp h
      have he : y = x := calc
        y = y-theta+theta := (sub_add_cancel _ _).symm
        _ = x-theta+theta := congrArg (fun z : ZMod 11 => z+theta) hEq
        _ = x := sub_add_cancel _ _
      simpa only [he] using hy
  let eps : ℂ := -(c22R3QuadraticSign t : ℂ)
  have heps : eps^2 = 1 := by
    rcases hTS with hs | hs <;> norm_num [eps,hs]
  refine ⟨eps,heps,?_⟩
  intro x
  let y := x-theta
  change c22Rank20RetainedCenterSign eps y = if x ∈ T then (-1 : ℂ) else 1
  by_cases hy : y = 0
  · have hx : x ∉ T := fun h => ((hSquare y).mp ((hMove x).mp h)).1 hy
    rw [hy,c22Rank20_retainedCenterSign_zero,ite_eq_right hx]
  · have hYS : c22R3QuadraticSign y = 1 ∨ c22R3QuadraticSign y = -1 :=
      c22_r3_quadraticSign_values_of_ne_zero y hy
    have hMem : x ∈ T ↔ c22R3QuadraticSign y = c22R3QuadraticSign t := by
      calc
        _ ↔ y ∈ U := hMove x
        _ ↔ y^5 = t^5 := hFibre y
        _ ↔ _ := by
          rw [← c22_r3_quadraticSign_cast y,← c22_r3_quadraticSign_cast t]
          exact ⟨c22_int_sign_eq_of_cast_eq _ _ hYS hTS,
            fun h => congrArg (fun z : ℤ => (z : ZMod 11)) h⟩
    by_cases hx : x ∈ T
    · have he := hMem.mp hx
      rcases hTS with hs | hs <;>
        norm_num [c22Rank20RetainedCenterSign,eps,hy,hx,he,hs]
    · have hn : c22R3QuadraticSign y ≠ c22R3QuadraticSign t := fun h => hx (hMem.mpr h)
      rcases hYS with hy' | hy' <;> rcases hTS with ht' | ht' <;>
        norm_num [c22Rank20RetainedCenterSign,eps,hy,hx,hy',ht'] at hn <;>
        norm_num [c22Rank20RetainedCenterSign,eps,hy,hx,hy',ht']

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
