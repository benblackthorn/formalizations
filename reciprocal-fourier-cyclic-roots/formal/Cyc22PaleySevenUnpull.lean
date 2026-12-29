module

import Cyc22PaleySixFieldFrames
public import Cyc22PaleySevenPull
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField

open SixField (tri arcs affine_inj choose_frame)

theorem physical_tone {A : Polynomial F} {p d z h t : F}
    (hd : d ≠ 0) (hz : z ≠ 0) (ht : t=2 ∨ t=3) (hh : h ∈ tri t)
    (he : pull A p d z = rotor h) :
    ∃ k w : F, w ≠ 0 ∧ ∀ x : F, A.eval x = w*(x-k)^5 := by
  have hv : 4-h ≠ 0 := sub_ne_zero.mpr (fun eq => by
    rw [← eq] at hh
    exact (show (4:F) ∉ tri t by rcases ht with rfl|rfl <;> decide) hh)
  have hm := pow_ne_zero 5 hd
  refine ⟨p+h*d,z*(4-h)^5 / d^5,div_ne_zero (mul_ne_zero hz (pow_ne_zero 5 hv)) hm,?_⟩
  intro x
  obtain ⟨u,rfl⟩ := affine_value p hd x
  rw [undo_pull A p d z u hz,he,rotor_eval,tone,
    show p+u*d-(p+h*d) = d*(u-h) by ring,mul_pow,
    ← mul_assoc (z*(4-h)^5/d^5) (d^5) ((u-h)^5),div_mul_cancel₀ _ hm]
  ring

theorem masks_face {A : Polynomial F} {P N : Keys} {s : F}
    (ha : A.natDegree < 6) (hs : s ≠ 0)
    (hp : 0 < P.card) (hn : 0 < N.card) (ht : (P ∪ N).card = 8)
    (he : ∀ i ∈ P, A.eval i = s) (ho : ∀ i ∈ N, A.eval i = -s) :
    ∃ k w : F, w ≠ 0 ∧ ∀ x : F, A.eval x = w*(x-k)^5 := by
  obtain ⟨p,d,t,hd,hf,hg⟩ := choose_frame
    (P := (P ∪ N)ᶜ) (by rw [key_compl,ht])
  have hh : ∀ i ∉ tri t, A.eval (p+i*d)=s ∨ A.eval (p+i*d)= -s := by
    intro i hi
    have hu : p+i*d ∈ P ∪ N := by
      by_contra hv
      have hv' := Finset.mem_compl.mpr hv
      rw [hg] at hv'
      obtain ⟨r,hr,hk⟩ := Finset.mem_image.mp hv'
      exact hi ((affine_inj p hd hk) ▸ hr)
    exact (Finset.mem_union.mp hu).imp (he _) (ho _)
  obtain ⟨z,hz,h|⟨r,hr,ht'⟩⟩ := pull_test ha hf hs hh
  · have hc : ∀ i : F, A.eval i=z := by
      intro i
      obtain ⟨u,rfl⟩ := affine_value p hd i
      rw [undo_pull A p d z u hz,h,Polynomial.eval_C,mul_one]
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
    obtain ⟨y,hy⟩ := Finset.card_pos.mp hn
    have e : s= -s := (he x hx).symm.trans ((hc x).trans ((hc y).symm.trans (ho y hy)))
    exact ((by decide : ∀ a : F, a ≠ 0 → a ≠ -a) s hs e).elim
  · exact physical_tone hd hz hf hr ht'

end SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
