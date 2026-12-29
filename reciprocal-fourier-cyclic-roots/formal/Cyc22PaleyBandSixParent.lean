module

public import Cyc22PaleyBandSixVisit
public import Cyc22PaleySubmasks
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

theorem long_sum (z : F) (i : Fin 5) :
    (∑ x ∈ longer z (fourRay i), x) = 5*z := by
  rw [← long_read,arcs,Finset.sum_image (affine_inj z (four_ray_ne i)).injOn]
  rw [Finset.sum_add_distrib,Finset.sum_const,← Finset.sum_mul,
    show Five.normC.card = 5 by decide,show (∑ x ∈ Five.normC, x) = 0 by decide]
  simp [nsmul_eq_mul]

/-- Either both short sites survive and fix the parameter directly, or
all five long sites survive and their first moment recovers the centre.
The remaining short site determines the unoriented radius. -/
theorem recover {E D : Keys} {z w : F} {i j : Fin 5} (h : E.card + D.card = 6)
    (he : E ⊆ longer z (fourRay i)) (hd : D ⊆ shorter z (fourRay i))
    (he' : E ⊆ longer w (fourRay j)) (hd' : D ⊆ shorter w (fourRay j)) :
    z = w ∧ i = j := by
  have a := Finset.card_le_card he
  have b := Finset.card_le_card hd
  rw [long_size z (four_ray_ne i)] at a
  rw [short_size] at b
  by_cases hh : D.card = 2
  · have hz := Finset.eq_of_subset_of_card_le hd (by rw [short_size,hh])
    have hw := Finset.eq_of_subset_of_card_le hd' (by rw [short_size,hh])
    exact four_wings_unique (z := z) (w := w) (i := i) (j := j) (hz.symm.trans hw)
  · have hc : E.card = 5 := by omega
    have hz := Finset.eq_of_subset_of_card_le he
      (by rw [long_size z (four_ray_ne i),hc])
    have hw := Finset.eq_of_subset_of_card_le he'
      (by rw [long_size w (four_ray_ne j),hc])
    have hs := congrArg (fun S : Keys => ∑ x ∈ S, x) (hz.symm.trans hw)
    rw [long_sum,long_sum] at hs
    have heq := mul_left_cancel₀ (show (5 : F) ≠ 0 by decide) hs
    subst w
    refine ⟨rfl,?_⟩
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < D.card)
    by_contra hn
    exact Finset.disjoint_left.mp (four_pair_disjoint z hn) (hd hx) (hd' hx)

theorem cut_unique {U : Shore} {r s : ColLabel} (hu : U.card = 6)
    (h : U ⊆ colMask r) (h' : U ⊆ colMask s) : r = s := by
  obtain ⟨z,i,b⟩ := r
  obtain ⟨w,j,c⟩ := s
  have e := subkeys h 0
  have d := subkeys h 1
  have e' := subkeys h' 0
  have d' := subkeys h' 1
  have ht := key_total U
  cases b <;> cases c
  all_goals simp only [colMask,pack_even,pack_odd] at e d e' d'
  · obtain ⟨rfl,rfl⟩ := recover (by omega) e d e' d'
    rfl
  · have he := Finset.card_le_card e'
    have hd := Finset.card_le_card d
    rw [short_size] at he hd
    omega
  · have he := Finset.card_le_card e
    have hd := Finset.card_le_card d'
    rw [short_size] at he hd
    omega
  · obtain ⟨rfl,rfl⟩ := recover (by omega) d e d' e'
    rfl

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
