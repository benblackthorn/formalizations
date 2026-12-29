module

public import RFFibreInput

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre

open Module LocalChart Compactness Escape Decone

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  {w : I → ℂ} {R : Finset I} (A : Entry L w R)
  (P : Patch L) (η : I → ℂ) (ht : ∑ i, η i = 0) (hr : ∑ i ∈ R, η i ≠ 0)

theorem compare_lift (p : P.Zeros η) :
    (compareAt A P η ht hr ℂ (scalar (P.equations η) p)).val =
      chart A η (P.representative p.val) := by
  obtain ⟨ho, hc, _⟩ := P.root_to_original η ht p.property
  have hg := (exterior A).regular ho
  have ho' : A.D.Ordinary (P.representative p.val) := by
    change Ordinary A.D.ell _
    rw [A.labels]
    exact ho
  have hc' : A.D.omega η (P.representative p.val) = 0 := by
    change logForm A.D.ell η _ = 0
    rw [A.labels]
    exact hc
  have e := compare_read A P η ht hr (scalar (P.equations η) p)
  rw [chart_input A P η ht p hg ho' hc'] at e
  exact (congrArg Subtype.val e).trans
    (moving_readback A.P (basisAt A) η _ hg ho' hc' ht (support A η hr))

theorem literal_match (p : P.Zeros η) (q : solutions (chartSystem A η))
    (h : chart A η (P.representative p.val) = q.val) :
    (comparison A P η ht hr).Matches p q :=
  compare_matches A P η ht hr p q ((compare_lift A P η ht hr p).trans h)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre
