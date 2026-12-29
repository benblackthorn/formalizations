module

public import RFAffineNormal

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone

open Module LocalChart

namespace Patch

variable {I E : Type*} [Fintype I] [DecidableEq I] [AddCommGroup E] [Module ℂ E]
  [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} (P : Patch L)
  {S : Type*} [CommRing S] [Algebra ℂ S]

variable (η : I → ℂ) (ht : ∑ i, η i = 0)

/-- Normalized ambient solution recovered from a root of the patch system. -/
noncomputable abbrev decode (v : P.Roots η S) : Normal L (L P.j) η S where
  z := P.atCoords (P.x v.val)
  h := P.invs v.val
  gauge := P.at_gauge _
  reciprocal := ((P.system_iff η ht _).mp v.property).1
  critical := ((P.system_iff η ht _).mp v.property).2

/-- Values of the patch coordinates and inverse variables at a normalized solution. -/
noncomputable abbrev recordData (p : Normal L (L P.j) η S) : P.J → S :=
  Sum.elim (fun k => p.z (P.u k)) p.h

omit [DecidableEq I] in
theorem reconstruct (p : Normal L (L P.j) η S) :
    P.atCoords (P.x (P.recordData η p)) = p.z := P.at_read p.z p.gauge

/-- Root of the patch system obtained by recording a normalized solution. -/
noncomputable abbrev encode (p : Normal L (L P.j) η S) : P.Roots η S :=
  ⟨P.recordData η p, (P.system_iff η ht _).mpr
    ⟨by rw [reconstruct]; exact p.reciprocal, p.critical⟩⟩

/-- The polynomial system represents the original decone functor. -/
@[expose] noncomputable def ordinary (A : Type*) [CommRing A] [Algebra ℂ A] :
    P.Roots η A ≃ Normal L (L P.j) η A where
  toFun := P.decode η ht
  invFun := P.encode η ht
  left_inv v := by
    apply Subtype.ext
    funext i
    rcases i with k | i
    · exact P.at_coord (P.x v.val) k
    · rfl
  right_inv p := normal_unique _ _ (P.reconstruct η p)

omit [DecidableEq I] in
theorem ordinary_z (v : P.Roots η S) :
    (P.ordinary η ht S v).z = P.atCoords (P.x v.val) := rfl

end Patch

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone
