module

import Cyc22SquarePrimeCut
import RFT41C14Select
public import Cyc22EraseFourKernel

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming split_zero → double_zero
open RF.T41.Fourteen.Newton renaming opp → other

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Chi Sound Recover

variable {q : ℂ} {r k : Bool} {w : MapKey} {p : LayerPair} {f : G → ℂ}

theorem plus_slot (hq : IsPrimitiveRoot q 22)
    (h : Null q (wider r true w) (put k p) f) :
    Slot q w p (colPart q r w f k) (colPart q r w f (!k)) := by
  let y := colPart q r w f k
  let z := colPart q r w f (!k)
  have rep : columns q r k w y z = f := col_inverse hq r k w f
  have long (x : Key) (hx : x ∉ (row true).1) : ft q w y (fld x) + ft q w z (fld x) = 0 := by
    have e := h.ann _ ((wide_long r true w x).mpr hx)
    erw [← rep, columns_at hq, ite_eq_left rfl] at e
    exact e
  have short (x : Key) (hx : x ∈ (row true).2) : ft q w y (fld x) - ft q w z (fld x) = 0 := by
    have e := h.ann _ ((wide_short r true w x).mpr hx)
    erw [← rep, columns_at hq, ite_eq_right (other r)] at e
    exact (mul_eq_zero.mp e).resolve_left (sign_ne true k)
  have zero : ft q w y 0 = 0 ∧ ft q w z 0 = 0 :=
    double_zero (long 0 (by decide)) (short 0 (by decide))
  refine ⟨?_, ?_, ?_, zero.2, ?_⟩
  · rintro ⟨hy, hz⟩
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
  · intro t ne
    change ft q w y t = X t * ft q w z t
    have test : ∀ x : Key, x ≠ 1 →
        fld x = 0 ∨ (x ∉ (row true).1 ∧ chi (fld x) = -1) ∨
          (x ∈ (row true).2 ∧ chi (fld x) = 1) := by decide
    rcases test t ne with e | ⟨hx, e⟩ | ⟨hx, e⟩
    · change t = 0 at e
      rw [e, zero.1, zero.2, mul_zero]
    · have c : X t = -1 := by
        change chi t = -1 at e
        simp [X, e]
      rw [c, neg_one_mul]
      exact eq_neg_of_add_eq_zero_left (long t hx)
    · have c : X t = 1 := by
        change chi t = 1 at e
        simp [X, e]
      rw [c, one_mul]
      exact sub_eq_zero.mp (short t hx)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Short
end
