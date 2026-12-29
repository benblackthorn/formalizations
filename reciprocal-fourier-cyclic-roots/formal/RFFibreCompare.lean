module

public import RFFibreMoving

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre

open Module LocalChart Compactness Escape Decone

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  {w : I → ℂ} {R : Finset I} (A : Entry L w R)
  (P : Patch L) (η : I → ℂ) (ht : ∑ i, η i = 0) (hr : ∑ i ∈ R, η i ≠ 0)
  {S : Type*} [CommRing S] [Algebra ℂ S]

/-- Total zero and a nonzero moving sum are the only weight tests.
The ordinary gauge need not be exterior to the active circuit. -/
noncomputable abbrev compareAt (B : Type*) [CommRing B] [Algebra ℂ B] :
    Point (P.equations η) B ≃ Point (chartSystem A η) B :=
  (((((ordinaryPoint P η B).trans (P.ordinary η ht B)).trans
      ((standard P).between (exterior A) η B)).trans (originalData A η B)).trans
      (movingEquiv A.P (basisAt A) η (support A η hr) ht B).symm).trans
      (movingPoint A η B).symm

theorem compare_read (p : Point (P.equations η) S) :
    movingPoint A η S (compareAt A P η ht hr S p) =
      (movingEquiv A.P (basisAt A) η (support A η hr) ht S).symm
        (originalData A η S ((exterior A).rebase
          (P.ordinary η ht S (ordinaryPoint P η S p)))) := rfl

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre
