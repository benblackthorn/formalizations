module

public import RFT41SliceAmbient

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil

open Module Decone Loss Compactness Fibre LocalChart

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  (P : Patch L) (d : I)
  {A : Type*} [CommRing A] [Algebra ℂ A]

variable (hj : P.j ≠ d) {a : E} (ha : L d a = 1)

theorem on_slice_zero (p : Point (sliceRows P d) A) :
    adjusted P d hj (oldInv P d p.val) (P.invs p.val d) = 0 :=
  mark_zero P d hj p (by rw [on_slice P d p, zero_mul])

/-- Extract the normalized wall solution from a root of the slice equations. -/
noncomputable abbrev sliceNormal (ha : L d a = 1) (p : Point (sliceRows P d) A) :
    Normal (sliced L d) (traceMap L d (L P.j)) (oldW P d hj) A where
  z := intoWall d ha (location P p.val)
  h := oldInv P d p.val
  gauge := (into_read d ha _ (on_slice P d p) _).trans (P.at_gauge _)
  reciprocal i := by
    rw [sliced, into_read d ha _ (on_slice P d p)]
    exact mark_old P d p i
  critical := by
    apply LinearMap.ext
    intro u
    rw [sliced_form, LinearMap.zero_apply]
    have h := DFunLike.congr_fun (on_slice_zero P d hj p) u.val
    rw [adjusted_apply, show L d u.val = 0 from u.property,
      zero_smul, add_zero, LinearMap.zero_apply] at h
    exact h

include ha in
theorem forced_slot (p : Point (sliceRows P d) A) :
    P.invs p.val d = -oldForm P d hj (oldInv P d p.val) a := by
  have h := DFunLike.congr_fun (on_slice_zero P d hj p) a
  rw [adjusted_apply, ha, one_smul, LinearMap.zero_apply] at h
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.ProductPencil
