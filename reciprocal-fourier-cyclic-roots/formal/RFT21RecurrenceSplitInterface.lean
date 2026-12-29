module

public import RFT21RecurrenceProductInterface
public import RFT21MinorIsoInterface

public section

/- Genuine deletion/contraction recurrence on every smaller labelled
   complex space. The only weights used in the children are the
   residual ones away from e; no shape assumption survives. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Deletion.Recurrence
open scoped BigOperators Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Koszul Residual
open Readback (slot slot_ext)
namespace Step
variable (D : Step ι)

open Minor

/-- Graph algebra of the selected minor with the residual weights. -/
abbrev child (t : Bool) := Coords (smaller D.e D.V t) (Minor.anchor D.ne)
  (trim D.e (residual D.o D.e))

/-- Variable set to zero for the chosen minor. -/
abbrev letter (t : Bool) : RawRing ι := if t then D.first else D.second

theorem branch_equiv (t : Bool) :
    Nonempty ((RawRing ι ⧸ enlarge D.prior (D.letter t)) ≃ₐ[ℂ] D.child t) := by
  obtain ⟨E,hx,hd⟩ := D.field_iso 1 (Or.inr rfl)
  have at_mark : E (mark D.V D.o D.e (D.u (1:ℂ)) t) =
      Ideal.Quotient.mkₐ ℂ (D.closed 1) (D.letter t) := by
    cases t
    · exact hd D.e
    · exact hx D.e
  obtain ⟨P,_⟩ := Residual.cut_equiv (D.closed 1) (D.letter t) E _ at_mark
  obtain ⟨Q,_⟩ := cut_equivalence t D.ne D.col D.live D.vanishing
  have a : enlarge (D.closed 1) (D.letter t) = enlarge D.prior (D.letter t) := by
    cases t
    · exact D.absorb D.second D.first (by rw [mul_comm,full_product])
    · exact D.absorb D.first D.second D.full_product
  rw [← a]
  have Ecut := P.symm.trans Q
  rw [u,at_end] at Ecut
  exact ⟨Ecut⟩

theorem branch (t : Bool) :
    Module.finrank ℂ (RawRing ι ⧸ enlarge D.prior (D.letter t)) =
      Module.finrank ℂ (D.child t) := by
  obtain ⟨E⟩ := D.branch_equiv t
  exact E.toLinearEquiv.finrank_eq

theorem start : Module.finrank ℂ (Coords D.V D.o D.w) = Module.finrank ℂ (D.K 0) := by
  obtain ⟨E,_⟩ := D.field_iso 0 (Or.inl rfl)
  refine Eq.trans ?_ E.toLinearEquiv.finrank_eq
  change _ = Module.finrank ℂ (Coords D.V D.o (D.u (0 : ℂ)))
  rw [u,at_start]

theorem recurrence :
    Module.finrank ℂ (Coords D.V D.o D.w) =
      Module.finrank ℂ (D.child true) + Module.finrank ℂ (D.child false) :=
  D.start.trans (D.endpoints_same.trans (D.product_add.trans
    (congrArg₂ Nat.add (D.branch true) (D.branch false))))

end Step
end Deletion.Recurrence
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
