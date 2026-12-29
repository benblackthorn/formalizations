module

public import Cyc22DigitsLabelCentralFlatQuadSevenOrders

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

namespace Exterior

open Sixth Unwind

/-- Remove the identity, and only the identity, from the residue grid. -/
abbrev surplus (A B : Triple) := reducedGrid A B - (1 : Grid Series)

/-- Series entry with its zeroth coefficient suppressed. -/
abbrev entry (A B : Triple) (i j : Fin 4) (n : ℕ) :=
  if n = 0 then (0:F) else element A B i j n

theorem element_start (A B : Triple) (i j : Fin 4) :
    element A B i j 0 = if i = j then 1 else 0 := by
  have hl : j.val ≤ 3 := by omega
  rw [element,Nat.add_zero,div_self (unit_fact (by omega)),residue_small _ _ hl,
    residue_small _ _ hl,ite_eq_left rfl,one_mul,one_mul]
  simp only [Fin.val_inj,eq_comm]

theorem surplus_get (A B : Triple) (i j : Fin 4) {n : ℕ} (hn : n ≤ 6) :
    ((surplus A B) i j).coeff n = entry A B i j n := by
  rw [surplus,Matrix.sub_apply,Polynomial.coeff_sub,reducedGrid,Matrix.of_apply,
    packet_get _ hn,Matrix.one_apply,entry]
  by_cases h : n = 0
  · subst n
    rw [element_start]
    by_cases hij : i = j <;> simp [hij]
  by_cases hij : i = j <;> simp [hij,h,Polynomial.coeff_one]

theorem early_zero (A B : Triple) (i j : Fin 4) (n : ℕ) (hn : n < delay j) :
    entry A B i j n = 0 := by
  by_cases h : n = 0
  · rw [entry,ite_eq_left h]
  rw [entry,ite_eq_right h,element]
  by_cases h₁ : j.val + n ≤ 3
  · rw [residue_small _ _ h₁ j,ite_eq_right (by omega : j.val + n ≠ j.val),mul_zero,zero_mul]
  have h₂ : j = 3 ∧ n = 1 := by
    fin_cases j <;> simp [delay] at hn h₁ ⊢ <;> omega
  obtain ⟨rfl,rfl⟩ := h₂
  rw [show residue A ((3 : Fin 4).val+1) 3 = 0 by rfl,mul_zero,zero_mul]

theorem surplus_order (A B : Triple) : Delayed (surplus A B) := by
  intro i j n hn
  have hj : delay j ≤ 4 := by fin_cases j <;> decide
  rw [surplus_get _ _ _ _ (by omega : n ≤ 6)]
  exact early_zero A B i j n hn

theorem small_determinant (A B : Triple) {n : ℕ} (hn : n ≤ 6) :
    (reducedGrid A B).det.coeff n =
      ((1:Series) + singles (surplus A B) + pairs (surplus A B)).coeff n := by
  have h := principal (surplus A B)
  rw [show (1 : Grid Series) + surplus A B = reducedGrid A B by
    rw [surplus,add_comm,sub_add_cancel]] at h
  rw [h,Polynomial.coeff_add,(surplus_order A B).rest n (by omega),add_zero]

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
