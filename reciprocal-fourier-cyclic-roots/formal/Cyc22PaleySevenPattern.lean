module

public import Cyc22PaleySixFieldCoordinates
public import Cyc22PaleySevenQuintic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField

open Polynomial

/-- Translated fifth power weighted by the fifth power of the displacement from four. -/
@[expose] def rotor (h : F) : Polynomial F := C ((4-h)^5)*(X-C h)^5

theorem rotor_eval (h x : F) : (rotor h).eval x = tone h x := by
  simp [rotor,tone]

theorem rotor_degree (h : F) : (rotor h).natDegree < 6 := by
  unfold rotor
  apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
  apply lt_of_le_of_lt natDegree_pow_le
  rw [natDegree_X_sub_C]; decide

variable {A : Polynomial F}

theorem to_rotor (ha : A.natDegree < 6) {h : F} (he : strip (values A) = strip (tone h)) :
    A = rotor h := by
  apply strip_eq ha (rotor_degree h)
  rw [he,show values (rotor h) = tone h from funext (rotor_eval h)]

theorem projected_shape {t : F} (ha : A.natDegree < 6) (ho : A.eval 4 = 1)
    (ht : t=2 ∨ t=3) (hu : ∀ i ∉ SixField.tri t, IsSign (A.eval i)) :
    A = C 1 ∨ ∃ h ∈ SixField.tri t, A = rotor h := by
  obtain ⟨a,b,c,d,e,he⟩ := strip_cases (f := values A) ho (fun i hi => hu i (by
    rcases ht with rfl|rfl
    · exact (by decide : ∀ j ∈ ({5,6,7,8,9} : Keys), j ∉ SixField.tri 2) i hi
    · exact (by decide : ∀ j ∈ ({5,6,7,8,9} : Keys), j ∉ SixField.tri 3) i hi))
  have h₁ : BasicStrip (strip (values A)) ∨ strip (values A) = strip (tone t) := by
    rcases ht with rfl|rfl
    · have h₀ := hu 10 (by decide)
      have h₂ := hu 3 (by decide)
      rw [eval_ten ha,he] at h₀
      rw [eval_three ha,he] at h₂
      rw [he]
      exact frame_two a b c d e h₀ h₂
    · have h₀ := hu 10 (by decide)
      have h₂ := hu 2 (by decide)
      rw [eval_ten ha,he] at h₀
      rw [eval_two ha,he] at h₂
      rw [he]
      exact frame_three a b c d e h₀ h₂
  rcases h₁ with (h|h|h)|h
  · left
    apply strip_eq ha (by rw [natDegree_C]; decide)
    simpa only [Flat,strip,values,eval_C] using h
  · exact .inr ⟨0,by simp [SixField.tri],to_rotor ha h⟩
  · exact .inr ⟨1,by simp [SixField.tri],to_rotor ha h⟩
  · exact .inr ⟨t,by simp [SixField.tri],to_rotor ha h⟩

end SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
