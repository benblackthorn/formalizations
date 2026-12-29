module

public import Cyc22PlaneCharacter
public import Cyc22ReverseQuotient
public import Mathlib.FieldTheory.Finite.Basic

/-! The oriented four-point pattern and the two nonzero fifth-power classes. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror

attribute [local instance] primeFact

/-- Five nonzero quadratic residues modulo eleven. -/
abbrev P : Keys := {1,3,4,5,-2}
/-- Five quadratic nonresidues modulo eleven. -/
abbrev N : Keys := (Finset.univ : Keys).filter fun x => x^5 = -1
/-- Four positions forming the short Paley layer. -/
abbrev short : Keys := {5,-5,-2,-4}

theorem classes (x : F) : x = 0 ∨ x^5 = 1 ∨ x^5 = -1 := by
  by_cases hx : x = 0
  · exact Or.inl hx
  right
  have j := FiniteField.pow_card x
  rw [ZMod.card] at j
  have h : (x^5-1)*(x^5+1) = 0 := by
    apply mul_left_cancel₀ hx
    linear_combination j
  exact (mul_eq_zero.mp h).imp sub_eq_zero.mp add_eq_zero_iff_eq_neg.mp

theorem in_P (x : F) : x ∈ P ↔ x^5 = 1 := by
  have he : (x-1)*(x-3)*(x-4)*(x-5)*(x+2) = x^5-1 := by
    have hh : (11 : F) = 0 := by decide
    linear_combination (-x^4+3*x^3+x^2-14*x+11)*hh
  rw [← sub_eq_zero,← he]
  simp only [P,Finset.mem_insert,Finset.mem_singleton,mul_eq_zero,sub_eq_zero,
    add_eq_zero_iff_eq_neg,or_assoc]

theorem in_N (x : F) : x ∈ N ↔ x^5 = -1 := by simp [N]

theorem opposite (x : F) : -x ∈ N ↔ x ∈ P := by
  rw [in_N,in_P,show (-x)^5= -(x^5) by ring,neg_inj]

theorem N_as_image : N = P.image (fun x => -x) := by
  ext x
  constructor
  · intro h
    exact Finset.mem_image.mpr ⟨-x,(opposite _).mp (by simpa using h),neg_neg _⟩
  intro h
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
  exact (opposite y).mpr hy

theorem counts : P.card = 5 ∧ N.card = 5 := by
  have hp : P.card = 5 := by decide
  refine ⟨hp,?_⟩
  rw [N_as_image,Finset.card_image_of_injective _ (fun _ _ h => neg_inj.mp h),hp]

theorem split_classes : Disjoint P N ∧ P ∪ N = Finset.univ.erase 0 := by
  have h : (1 : F) ≠ -1 := by decide
  constructor
  · exact Finset.disjoint_left.mpr fun x hx hy =>
      h (((in_P x).mp hx).symm.trans ((in_N x).mp hy))
  ext x
  rw [Finset.mem_union,in_P,in_N,Finset.mem_erase]
  by_cases hx : x = 0
  · subst x
    simp
  exact iff_of_true ((classes x).resolve_left hx) ⟨hx,Finset.mem_univ _⟩

export Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane (tone)

/-- Quadratic character of the displacement from the chosen position. -/
@[expose] def word (e t : F) : ℤ := tone (e-t)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
