module

public import Cyc22PaleySixFieldFrames
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

/-- One coordinate substitution on both *ordered* colour sets. -/
theorem paired_frame {P : Keys} (hp : P.card = 3) (N : Keys) :
    ∃ (p d t : F) (W : Keys),
      d ≠ 0 ∧ (t = 2 ∨ t = 3) ∧ P = arcs p d (tri t) ∧
      N = arcs p d W ∧ W.card = N.card := by
  obtain ⟨p,d,t,hd,ht,he⟩ := choose_frame hp
  have hn : p ≠ p+d := fun e => hd (add_left_cancel (e.symm.trans (add_zero p).symm))
  refine ⟨p,d,t,normalKeys p (p+d) N,hd,ht,he,?_,?_⟩
  · have h := map_back hn N
    rw [add_sub_cancel_left] at h
    exact h.symm
  · rw [normalKeys,Finset.card_image_of_injective _ (twoCoord_inj hn)]

theorem frame_values {A : Polynomial F} {p d t s : F} (hd : d ≠ 0)
    (ht : t = 2 ∨ t = 3) (ha : A.natDegree < 5)
    (he : ∀ x ∈ arcs p d (tri t), A.eval x = s) :
    ∃ b : F, ∀ x : F, A.eval x-s =
      (A.coeff 4*x+b)*((x-p)*(x-(p+d))*(x-(p+t*d))) := by
  have ht₀ : t ≠ 0 := by rcases ht with rfl|rfl <;> decide
  have ht₁ : t ≠ 1 := by rcases ht with rfl|rfl <;> decide
  have hi := affine_inj p hd
  have h₁ : p+0*d ≠ p+1*d := fun e => zero_ne_one (hi e)
  have h₂ : p+0*d ≠ p+t*d := fun e => ht₀ (hi e).symm
  have h₃ : p+1*d ≠ p+t*d := fun e => ht₁ (hi e).symm
  simp only [zero_mul,add_zero,one_mul] at h₁ h₂ h₃
  simp only [arcs,tri,Finset.image_insert,Finset.image_singleton,zero_mul,
    add_zero,one_mul] at he
  exact divide_three ha h₁ h₂ h₃ (he _ (by simp)) (he _ (by simp)) (he _ (by simp))

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
