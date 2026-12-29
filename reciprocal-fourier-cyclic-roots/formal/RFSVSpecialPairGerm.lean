module

public import RFSVSpecialNumerator
public import RFSVSpecialDescend

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

open Polynomial Koszul

variable {k A B : Type*} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra k[X] A] [Algebra k[X] B] [IsScalarTower k k[X] A] [IsScalarTower k k[X] B]
  {u : A} {v : B}

variable {ε : k} {e : Localization.Away u ≃ₐ[k[X]] Localization.Away v}
  {α : AtLevel ε A →ₐ[k] k} {β : AtLevel ε B →ₐ[k] k}

/-- Same character on the common open implies equality of the full local
factors, with a readback of every matched pair of representatives. -/
theorem Paired.stalk (h : Paired ε e α β) :
    ∃ E : AtCharacter α ≃ₐ[k] AtCharacter β,
      ∀ x y, e (openMap u x) = openMap v y →
        E (germ α (reduceAt ε A x)) = germ β (reduceAt ε B y) := by
  let P := (charPoint α).asIdeal
  let Q := (charPoint β).asIdeal
  let : P.IsPrime := (charPoint α).isPrime
  let : Q.IsPrime := (charPoint β).isPrime
  obtain ⟨ψ, ha, hb⟩ := h.witness
  have hA (x : A) :
      x ∈ prepoint (baseIdeal ε A) P ↔ ψ (openMap u x) = 0 := by
    change α (reduceAt ε A x) = 0 ↔ _
    rw [ha]
  have hB (y : B) :
      y ∈ prepoint (baseIdeal ε B) Q ↔ ψ (e.symm (openMap v y)) = 0 := by
    change β (reduceAt ε B y) = 0 ↔ _
    rw [hb]
  obtain ⟨d, hd⟩ := across_open u v e _ _ ψ hA hB
  obtain ⟨E, hE⟩ := descend_local ε P Q d
  exact ⟨E, fun x y hx => hE x y (hd x y hx)⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special
