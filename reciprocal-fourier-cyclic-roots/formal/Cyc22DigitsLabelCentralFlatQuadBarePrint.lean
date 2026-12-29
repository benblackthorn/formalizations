module

public import Cyc22DigitsLabelCentralFlatQuadArrayExact

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

variable {x w a₀ d : F} {p : Masks} {b₀ c₀ : Bool} {y t : Quartet} {N : Keys}

/-- Choice of the third or fourth indexed flag set. -/
abbrev bareFlag (z : Bool) := flags (if z then 4 else 3)

/-- Boolean flag, affine row data, orientation bits and column parameters. -/
abbrev BareForm := Bool × (F × F) × Bool × Bool × F × F

/-- Permitted parameter tuples for the two bare flag sets. -/
def bareForms : Finset BareForm :=
  (Finset.univ : Finset Bool) ×ˢ (cuts 0 ×ˢ ((Finset.univ : Finset Bool) ×ˢ
    ((Finset.univ : Finset Bool) ×ˢ ((Finset.univ : Keys) ×ˢ (Finset.univ.erase 0 : Keys)))))

attribute [local irreducible] bareForms

/-- Displayed mask pair decoded from a bare parameter tuple. -/
abbrev barePrint (p : BareForm) :=
  display p.2.2.1 p.2.2.2.1 p.2.1.1 p.2.1.2 p.2.2.2.2.1 p.2.2.2.2.2 (bareFlag p.1)
    (cloud 0) wide

/-- Direct images of the bare flag forms. -/
abbrev flagFront := bareForms.image barePrint
/-- Opposite masks of the direct bare flag images. -/
abbrev flagBack := flagFront.image other

theorem bare_input {p : BareForm} :
    p ∈ bareForms ↔ p.2.1.2 ∈ slopes (shapeIndex 0) ∧ p.2.2.2.2.2 ≠ 0 := by
  obtain ⟨z,⟨x,a⟩,b,c,w,d⟩ := p
  simp only [bareForms,cuts,Finset.mem_product,Finset.mem_erase,Finset.mem_univ,true_and,
    and_true]

theorem bare_size : bareForms.card = 48400 := by
  simp only [bareForms,cuts,Finset.card_product,
    Finset.card_erase_of_mem (Finset.mem_univ (0 : F)),Finset.card_univ,ZMod.card,
    count_slopes]
  decide

theorem flag_face (z : Bool) : MatchFace (bareFlag z) (cloud 0) wide :=
  .inr (.inr ⟨by cases z <;> decide,.inl ⟨rfl,rfl⟩⟩)

theorem flag_clean (z : Bool) : Outside (bareFlag z) := face_sign (flag_face z)

theorem flag_inj : Function.Injective bareFlag := by
  intro i j
  cases i <;> cases j <;> decide

theorem wide_clean : Separated wide := (face_clean (flag_face false)).2

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
