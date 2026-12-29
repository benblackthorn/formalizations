module

public import RFFibreNatural

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre

open Module LocalChart Compactness Escape Decone

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  {w : I → ℂ} {R : Finset I} (A : Entry L w R)
  (P : Patch L) (η : I → ℂ) (ht : ∑ i, η i = 0) (hr : ∑ i ∈ R, η i ≠ 0)

/-- Universal points for the two complete quotients, over those
quotients themselves. The two lifts are inverse by naturality. -/
noncomputable abbrev comparison : Pair (P.equations η) (chartSystem A η) where
  forward := compareAt A P η ht hr _ (generic (P.equations η))
  back := (compareAt A P η ht hr _).symm (generic (chartSystem A η))
  undo := by rw [compare_symm_natural, liftPoint_generic, Equiv.symm_apply_apply]
  redo := by rw [compare_natural, liftPoint_generic, Equiv.apply_symm_apply]

theorem compare_matches (p : P.Zeros η) (q : solutions (chartSystem A η))
    (h : (compareAt A P η ht hr ℂ (scalar (P.equations η) p)).val = q.val) :
    (comparison A P η ht hr).Matches p q := by
  change baseChange (chartSystem A η) (atSolution (P.equations η) p)
    (compareAt A P η ht hr _ (generic (P.equations η))) = scalar (chartSystem A η) q
  rw [compare_natural, scalar_read]
  exact Subtype.ext h

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre
