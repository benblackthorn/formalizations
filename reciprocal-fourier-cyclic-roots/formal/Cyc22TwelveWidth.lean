module

public import Cyc22TwelveFilter
public import Cyc22SquareKeys
public import Cyc22PaleySixFieldPascal
import Mathlib.Algebra.Polynomial.Roots

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

theorem fewer_doubles {a b : ℕ} {P N : Keys} (h : SixField.Fault a b P N) :
    (P ∩ N).card < b := by
  obtain ⟨A, B, _, hb, hn, hp, hm⟩ := h
  have hdeg : B.natDegree < b := Or.resolve_left hb hn
  have hz : ∀ i ∈ P ∩ N, B.eval i = 0 := by
    intro i hi
    obtain ⟨hi₁,hi₂⟩ := Finset.mem_inter.mp hi
    have he : B.eval i + B.eval i = 0 := by
      have hx := hp i hi₁
      rw [sub_eq_zero.mp (hm i hi₂)] at hx
      exact hx
    have hh : (2 : F) * B.eval i = 0 := by rw [two_mul]; exact he
    exact (mul_eq_zero.mp hh).resolve_left (by decide)
  by_contra hh
  exact hn (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' B (P ∩ N)
    hz (lt_of_lt_of_le hdeg (le_of_not_gt hh)))

theorem covers_keys {p : Masks} (hf : Fits p) :
    majority p.1 ≤ (keys p.2 0 ∪ keys p.2 1).card := by
  have hu := Finset.card_union_add_card_inter (keys p.2 0) (keys p.2 1)
  rw [key_inter, key_total] at hu
  have := hf.1
  omega

theorem active_fault {q : C22ProjectiveRoot} {p : Masks} (h : p ∈ active q) :
    SixField.Fault (majority p.1) (9 - majority p.1) (keys p.2 0) (keys p.2 1) := by
  obtain ⟨hu,_,hf,hr,hm⟩ := mem_active.mp h
  have hs := key_total p.1
  have hmax := key_majority p.1
  have ha : majority p.1 ≤ 9 := by omega
  exact SixField.actual_fault (by omega) rfl (by omega) (covers_keys hf) hr

theorem strict_size {q : C22ProjectiveRoot} {p : Masks} (h : p ∈ active q) :
    (majority p.1 = 8 ∧ doubles p.2 = 0) ∨
    (majority p.1 = 7 ∧ (doubles p.2 = 0 ∨ doubles p.2 = 1)) := by
  have hd := fewer_doubles (active_fault h)
  rw [key_inter] at hd
  have hm := (mem_active.mp h).2.2.2.2
  omega

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
