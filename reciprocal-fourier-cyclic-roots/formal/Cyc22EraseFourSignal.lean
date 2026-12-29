module

import Cyc22SquarePrimeCut
import RFT41C14Select
public import Cyc22EraseFourFrameWide
public import Cyc22EraseFourDirections

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming split_zero → double_zero
open RF.T41.Fourteen.Newton renaming opp → other

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Schur
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi Sound Recover Short

variable {q : ℂ} {r k : Bool} {w : MapKey} {p : LayerPair} {f : G → ℂ}
  {M : Finset Key}

/-- Integer-character signs at the wide key x. In particular Fy+Fz, not
Fy−Fz, vanishes away from M and the hole; its value at the hole is free. -/
structure Signal (q : ℂ) (w : MapKey) (M : Finset Key) (p : LayerPair) (y z : Line) : Prop where
  labels : FourKeys M
  active : ¬ ((∀ i, y i = 0) ∧ (∀ i, z i = 0))
  missing : ∀ h : Key, h ∈ p.1 → y (fld h) = 0
  off : ∀ i : Key, i ∉ p.2 → z (fld i) = 0
  origin : ft q w z 0 = 0
  short : ∀ t ∈ M, ft q w y (fld t) - ft q w z (fld t) = 0
  long : ∀ t : Key, t ∉ insert 1 M → ft q w y (fld t) + ft q w z (fld t) = 0

theorem reduce (hq : IsPrimitiveRoot q 22) (s : FourKeys M)
    (h : Null q (put r (move w (shape M))) (put k p) f) :
    Signal q w M p (colPart q r w f k) (colPart q r w f (!k)) := by
  let y := colPart q r w f k
  let z := colPart q r w f (!k)
  have rep : columns q r k w y z = f := col_inverse hq r k w f
  have l (x : Key) (hx : x ∉ insert 1 M) : ft q w y (fld x) + ft q w z (fld x) = 0 := by
    have a : aff w x ∉ (move w (shape M)).1 := (not_congr (image_at w (insert 1 M) x)).mpr hx
    have e := h.ann _ ((long_at r (move w (shape M)) (aff w x)).mpr a)
    erw [← rep, columns_at hq, ite_eq_left rfl] at e
    exact e
  have u (x : Key) (hx : x ∈ insert 0 M) : ft q w y (fld x) - ft q w z (fld x) = 0 := by
    have a : aff w x ∈ (move w (shape M)).2 := (image_at w (insert 0 M) x).mpr hx
    have e := h.ann _ ((short_at r (move w (shape M)) (aff w x)).mpr a)
    erw [← rep, columns_at hq, ite_eq_right (other r)] at e
    exact (mul_eq_zero.mp e).resolve_left (sign_ne true k)
  have zero : ft q w y 0 = 0 ∧ ft q w z 0 = 0 :=
    double_zero (l 0 (by simp [s.zero])) (u 0 (by simp))
  refine ⟨s, ?_, ?_, ?_, zero.2, fun t ht => u t (Finset.mem_insert.mpr (Or.inr ht)), l⟩
  · rintro ⟨hy,hz⟩
    apply h.active
    rw [← rep]
    funext i
    simp [columns, y, z, hy, hz]
  · intro i hi
    have out : Split.tag k i ∉ put k p := fun h' => (long_at k p i).mp h' hi
    change sign r k * val q (fld w.1 * fld i) * f (Split.tag k i) = 0
    rw [h.off _ out, mul_zero]
  · intro i hi
    have out : Split.tag (!k) i ∉ put k p := fun h' => hi ((short_at k p i).mp h')
    change sign r (!k) * val q (fld w.1 * fld i) * f (Split.tag (!k) i) = 0
    rw [h.off _ out, mul_zero]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Schur
end
