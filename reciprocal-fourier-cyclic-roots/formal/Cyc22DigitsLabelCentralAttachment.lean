module

public import Cyc22DigitsLabelCentralProjection
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits.Center

open C22Incidence
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {X C D : Keys} {A B : Signal}
variable {h a u v y z : F} {b c : ℂ}

theorem attach_full (w : TwoTerms q X C D h y z A B b c)
    (p : Paint C D h a) (hf : C ∪ D = Finset.univ) (hh : h ∈ C) :
    FullPair q a Xᶜ y z := by
  refine ⟨b,c,w.active,?_⟩
  intro x hx
  have hx' := Finset.mem_compl.mp hx
  have he := project_gap w a hx'
  have he₀ (r : F) (_ : r ∈ Finset.univ) (hne : r ≠ h) :
      gap q a h A B r * capWave q ((h-r)*x) = 0 := by
    rw [gap_singletons w.channels p (hf.symm ▸ Finset.mem_univ r) (.inl hne),zero_mul]
  rw [Finset.sum_eq_single h he₀ (fun hn => (hn (Finset.mem_univ _)).elim),
    gap_centre w.channels hh,w.wave h] at he
  simp only [sub_self,zero_mul,capWave_zero,one_mul,mul_one,neg_inj] at he
  calc
    _ = scale q a * (tone x y*b+tone x z*c) - (b+c) := by unfold entry; ring
    _ = 0 := sub_eq_zero.mpr he.symm

theorem attach_hole (w : TwoTerms q X C D h y z A B b c)
    (p : Paint C D h a) (hu : C ∩ D = {u}) (hv : (C ∪ D)ᶜ = {v})
    (hh : h = u ∨ h = v) :
    HolePair q (u-h) (h-v) Xᶜ y z := by
  have hm : u ∈ C ∩ D := by rw [hu]; exact Finset.mem_singleton_self _
  have hw := (zeros_inter w.channels.plus w.channels.minus).2 _ hm
  rw [w.wave] at hw
  refine ⟨b,c,-(gap q a h A B v)/scale q a,w.active,hw,?_⟩
  intro x hx
  have he := project_gap w a (Finset.mem_compl.mp hx)
  have he₀ (r : F) (_ : r ∈ Finset.univ) (hne : r ≠ v) :
      gap q a h A B r * capWave q ((h-r)*x) = 0 := by
    have ht : r ∈ C ∪ D := by
      by_contra hn
      have ht' := Finset.mem_compl.mpr hn
      rw [hv,Finset.mem_singleton] at ht'
      exact hne ht'
    have hr : r ≠ h ∨ r ∈ C ∩ D := by
      by_cases e : r = h
      · rw [e]
        exact .inr ((hh.resolve_right (e ▸ hne)).symm ▸ hm)
      · exact .inl e
    rw [gap_singletons w.channels p ht hr,zero_mul]
  rw [Finset.sum_eq_single v he₀ (fun hn => (hn (Finset.mem_univ _)).elim)] at he
  apply mul_left_cancel₀ (scale_ne q p.unit)
  have hk : scale q a * (-(gap q a h A B v)/scale q a) = -(gap q a h A B v) := by
    rw [mul_comm,div_mul_cancel₀ _ (scale_ne q p.unit)]
  rw [← mul_assoc (scale q a) (_ / _) _,hk,neg_mul,he,neg_neg]

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
