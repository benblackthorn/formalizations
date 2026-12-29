module

public import Cyc22DigitsLabelCentralFlatCharges
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Ordinary nonnegative integer charge before reduction. -/
abbrev chargeTotal (a b d e g : ℕ) := a+2*b+6*d+8*e+9*g

private theorem block_sum {S T : Keys} (hs : S ⊆ T) (w : F)
    (hw : ∀ x ∈ T, chargeAt x = w) : baseSum S = (S.card : F)*w := by
  unfold baseSum
  rw [Finset.sum_congr rfl (fun i hi => hw i (hs hi)),Finset.sum_const,nsmul_eq_mul]

variable {A B D E G : Keys}

theorem Blocks.charges (h : Blocks A B D E G) :
    baseSum (bands A B D E G) =
      (chargeTotal A.card B.card D.card E.card G.card : F) := by
  have ha : baseSum A = (A.card : F)*1 := by
    apply block_sum h.one
    intro i hi
    simp only [charge1,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl <;> decide
  have hb : baseSum B = (B.card : F)*2 := by
    apply block_sum h.two
    intro i hi
    simp only [charge2,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl <;> decide
  have hd : baseSum D = (D.card : F)*6 := by
    apply block_sum h.six
    intro i hi
    simp only [charge6,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl <;> decide
  have he : baseSum E = (E.card : F)*8 := by
    apply block_sum h.eight
    intro i hi
    rw [Finset.mem_singleton.mp hi]
    decide
  have hg : baseSum G = (G.card : F)*9 := by
    apply block_sum h.nine
    intro i hi
    simp only [charge9,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl|rfl <;> decide
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.separate
  calc
    _ = baseSum A + baseSum B + baseSum D + baseSum E + baseSum G := by
      unfold baseSum bands
      rw [Finset.sum_union h₄,Finset.sum_union h₃,Finset.sum_union h₂,Finset.sum_union h₁]
    _ = _ := by
      rw [ha,hb,hd,he,hg,chargeTotal]
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      ring

theorem Blocks.multiple (h : Blocks A B D E G) (hz : baseSum (bands A B D E G) = 0) :
    chargeTotal A.card B.card D.card E.card G.card % 11 = 0 := by
  rw [h.charges] at hz
  exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ 11).mp hz)

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
