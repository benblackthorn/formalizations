module

public import Cyc22DigitsLabelCentralFlatQuadSevenLeading

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Low

variable {Y T D J N : Keys}

/-- Leading coefficient against the sign 1 minus twice the
indicator of the selected negative singletons. -/
@[expose] def striped (L N : Keys) (i : ℕ) : F :=
  ∑ x : F, (if x ∈ N then (-1:F) else 1) * (x^i * roots L x)

/-- The restricted unsigned moment after the field trace. -/
@[expose] def small (L N : Keys) (i : ℕ) : F :=
  ∑ x ∈ N, x^i * roots L x

/-- One variable if there are three doubles, otherwise the
two-variable squared-difference form divided by two. -/
@[expose] def signedHead (D J : Keys) : F :=
  let m := striped (fixed D J) (nodes D J)
  if (nodes D J).card = 2 then m 0 else m 0 * m 2 - (m 1)^2

theorem project {L : Keys} (i : ℕ) (hl : L.card + i < 10) (N : Keys) :
    striped L N i = -2 * small L N i := by
  have hu := (unit_trace.group L).below i (by omega)
  simp only [mul_one] at hu
  have hf : (Finset.univ.filter fun x : F => x ∈ N) = N := by ext; simp
  unfold striped small
  calc
    _ = (∑ x : F, x^i * roots L x) -
        2 * (∑ x : F, if x ∈ N then x^i * roots L x else 0) := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ N
      · rw [ite_eq_left hx,ite_eq_left hx]
        ring
      · rw [ite_eq_right hx,ite_eq_right hx]
        ring
    _ = _ := by rw [hu,← Finset.sum_filter,hf]; ring

theorem two_nodes (L : Keys) (hn : N.card = 2) :
    (∑ x ∈ N, weight L (N.erase x)) = small L N 0 := by
  obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hn
  have ea : ({a,b} : Keys).erase a = {b} := by
    ext x
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    grind
  have eb : ({a,b} : Keys).erase b = {a} := by
    ext x
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    grind
  have ha : a ∉ ({b}:Keys) := by simpa using hab
  simp only [small,Finset.sum_insert ha,Finset.sum_singleton,ea,eb,
    weight_one,pow_zero,one_mul]
  ring

theorem three_nodes (L : Keys) (hn : N.card = 3) :
    (∑ x ∈ N, weight L (N.erase x)) =
      (small L N 1)^2 - small L N 0 * small L N 2 := by
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := Finset.card_eq_three.mp hn
  have ea : ({a,b,c} : Keys).erase a = {b,c} := by
    ext x
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    grind
  have eb : ({a,b,c} : Keys).erase b = {a,c} := by
    ext x
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    grind
  have ec : ({a,b,c} : Keys).erase c = {a,b} := by
    ext x
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    grind
  have ha : a ∉ ({b,c}:Keys) := by simp [hab,hac]
  have hb : b ∉ ({c}:Keys) := by simpa using hbc
  simp only [small,Finset.sum_insert ha,Finset.sum_insert hb,Finset.sum_singleton,
    ea,eb,ec,weight_two L hab,weight_two L hac,weight_two L hbc]
  ring

theorem key_sizes (h : Frame Y T D J) :
    ((nodes D J).card = 2 ∨ (nodes D J).card = 3) ∧ (fixed D J).card ≤ 6 := by
  have hu := Finset.card_union_add_card_inter D J
  have hs := Finset.card_sdiff_add_card_inter J D
  rw [Finset.inter_comm J D] at hs
  have ht : D ∩ J ⊆ D ∪ J := fun _ hi =>
    Finset.mem_union.mpr (.inl (Finset.mem_inter.mp hi).1)
  unfold nodes fixed
  rw [Finset.card_sdiff_of_subset ht]
  have hd := h.d
  have hj := h.j
  have lo := h.lo
  have hi := h.hi
  omega

theorem signed_zero_iff (h : Frame Y T D J) :
    signedHead D J = 0 ↔ head D J = 0 := by
  obtain ⟨hn,hl⟩ := key_sizes h
  rw [← reduced_zero_iff h.d h.j]
  simp only [signedHead,reduced]
  rcases hn with hn | hn
  · rw [ite_eq_left hn,project (L := fixed D J) 0 (by omega),two_nodes _ hn]
    exact mul_eq_zero.trans (or_iff_right (by decide : (-2:F) ≠ 0))
  rw [ite_eq_right (by omega : (nodes D J).card ≠ 2),three_nodes _ hn,
    project (L := fixed D J) 0 (by omega),project (L := fixed D J) 1 (by omega),
    project (L := fixed D J) 2 (by omega)]
  set p := small (fixed D J) (nodes D J) 0
  set a := small (fixed D J) (nodes D J) 1
  set b := small (fixed D J) (nodes D J) 2
  rw [show -2*p*(-2*b) - (-2*a)^2 = -4*(a^2-p*b) by ring]
  exact mul_eq_zero.trans (or_iff_right (by decide : (-4:F) ≠ 0))

end Low

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
