module

public import Cyc22DigitsLabelCentralFlatJetDuoConcentric

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {u v h k : F} {N : Keys} {q : C22ProjectiveRoot}
  {y t : Labels} {A B : Signal}

theorem fork_first {r s x z : F} (hr : r ≠ s) (hx : x ≠ z) :
    r*x+s*z ≠ r*z+s*x := by
  intro he
  apply mul_ne_zero (sub_ne_zero.mpr hr) (sub_ne_zero.mpr hx)
  calc
    _ = (r*x+s*z)-(r*z+s*x) := by ring
    _ = 0 := sub_eq_zero.mpr he

theorem gate_absent {x : F} (h : x ∉ Sites t) (C : Vec Bits) : gateBits t C x = 0 := by
  simp only [Sites,Finset.mem_insert,Finset.mem_singleton,not_or] at h
  simp [gateBits,h.1,h.2.1,h.2.2]

/-- One overlap cannot yield a vanishing signed word.
No mean condition is needed for this obstruction. -/
theorem exclude_meet (hy : Clean y) (ht : Clean t) (m : Duo u v h k N)
    (h₀ : y 0 = t 0) (h₁ : y 1 ∉ Sites t) (h₂ : y 2 ∉ Sites t)
    (he : signedDuo N y t u v h k = 0) : False := by
  have hp := meet_zero he
  rw [act,gate_absent h₁,gate_absent h₂,mul_zero,mul_zero,add_zero,add_zero,
    h₀,gateBits,ite_eq_left rfl,ite_eq_right ht.1,ite_eq_right ht.2.1,add_zero,add_zero] at hp
  have ha := fork_first m.uv hy.2.2
  have hb := fork_first m.hk (show -(t 1) ≠ -(t 2) from fun e => ht.2.2 (neg_inj.mp e))
  change (pulse (u*y 1)*pulse (v*y 2)-pulse (u*y 2)*pulse (v*y 1)) *
    (pulse (h*(-t 1))*pulse (k*(-t 2))-pulse (h*(-t 2))*pulse (k*(-t 1))) = 0 at hp
  simp only [← pulse_add] at hp
  exact fork_product ha hb hp

theorem first_key {x : F} (hy : Clean y) (hx : x ∈ Sites y) :
    ∃ z, Clean z ∧ Sites z = Sites y ∧ z 0 = x := by
  obtain ⟨a,b,ha,he⟩ := Finset.card_eq_two.mp
    (show ((Sites y).erase x).card = 2 by rw [Finset.card_erase_of_mem hx,three_keys hy])
  have hn := Finset.notMem_erase x (Sites y)
  rw [he] at hn
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
  refine ⟨![x,a,b],⟨hn.1,hn.2,ha⟩,?_,rfl⟩
  change insert x ({a,b} : Keys) = _
  rw [← he,Finset.insert_erase hx]

theorem front_labels (hy : Clean y) (ht : Clean t) (m : Duo u v h k N)
    (w : DuoAt q y t u v h k N A B) (h₀ : y 0 = t 0) :
    y 1 ∈ Sites t ∨ y 2 ∈ Sites t := by
  by_contra hn
  obtain ⟨a,b⟩ := not_or.mp hn
  exact exclude_meet hy ht m h₀ a b (integral_duo hy ht m w)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
