module

public import RFFibreCompare

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre

open Module LocalChart Compactness Escape Decone

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  {w : I → ℂ} {R : Finset I} (A : Entry L w R)
  (P : Patch L) (η : I → ℂ) (ht : ∑ i, η i = 0) (hr : ∑ i ∈ R, η i ≠ 0)
  {S : Type*} [CommRing S] [Algebra ℂ S]

variable {B : Type*} [CommRing B] [Algebra ℂ B] (f : S →ₐ[ℂ] B)

theorem moving_change (q : Point (chartSystem A η) S) :
    movingPoint A η B (baseChange (chartSystem A η) f q) =
      changeMoving A.P (basisAt A) f η (movingPoint A η S q) := rfl

omit [DecidableEq I] in
theorem ordinary_change (p : Point (P.equations η) S) :
    ordinaryPoint P η B (baseChange (P.equations η) f p) =
      P.changeRoot f η (ordinaryPoint P η S p) := rfl

theorem compare_natural (p : Point (P.equations η) S) :
    baseChange (chartSystem A η) f (compareAt A P η ht hr S p) =
      compareAt A P η ht hr B (baseChange (P.equations η) f p) := by
  apply (movingPoint A η B).injective
  rw [moving_change, compare_read, compare_read, moving_symm_natural,
    originalData_natural, Gauge.natural, P.ordinary_natural, ordinary_change]

theorem compare_symm_natural (q : Point (chartSystem A η) S) :
    baseChange (P.equations η) f ((compareAt A P η ht hr S).symm q) =
      (compareAt A P η ht hr B).symm (baseChange (chartSystem A η) f q) := by
  apply (compareAt A P η ht hr B).injective
  rw [← compare_natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre
