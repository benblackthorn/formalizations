module

public import Cyc22DigitsLabelCentralFlatQuadBorderWord
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.ZMod.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

variable {y t : Quartet} {A B : Signal} {u v r d : F} {N : Keys}
  {l m : Four ℤ} {z : Four ℂ}

/-- Power differences between the triple and the distinguished quartet site. -/
abbrev steps (y : Quartet) (n : ℕ) : TripleJets.Labels := fun i => y.2 i ^ n - y.1 ^ n

/-- Bracket of the first three rows of power differences. -/
abbrev frameDet (y : Quartet) := br (steps y 1) (steps y 2) (steps y 3)

theorem frame_unit (hy : Separated y) : frameDet y ≠ 0 := by
  have he : frameDet y = (y.2 0-y.1)*(y.2 1-y.1)*(y.2 2-y.1)*vdm y.2 := by
    unfold frameDet steps br vdm
    ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero
    (sub_ne_zero.mpr (head_apart hy 0).symm)
    (sub_ne_zero.mpr (head_apart hy 1).symm))
    (sub_ne_zero.mpr (head_apart hy 2).symm)) (vdm_ne hy.2)

/-- Cross products of pairs of power-difference rows. -/
abbrev axes (y : Quartet) : Grid3 F :=
  ![axle (steps y 2) (steps y 3),axle (steps y 3) (steps y 1),
    axle (steps y 1) (steps y 2)]

theorem axes_read (y : Quartet) (i : Fin 3) (hn : n ≤ 3) :
    act (steps y n) (axes y i) = if n = col i then frameDet y else 0 := by
  have hz (x : TripleJets.Labels) : act (steps y 0) x = 0 := by
    simp only [steps,pow_zero,sub_self,act,zero_mul,zero_add]
  have h₁ := axle_kills (steps y 2) (steps y 3)
  have h₂ := axle_kills (steps y 3) (steps y 1)
  have h₃ := axle_kills (steps y 1) (steps y 2)
  have e₁ := br_rotate (steps y 1) (steps y 2) (steps y 3)
  have e₂ := (br_rotate (steps y 2) (steps y 3) (steps y 1)).trans e₁
  fin_cases i <;> interval_cases n
  · exact hz _
  · exact axle_eval _ _ _
  · exact h₁.1
  · exact h₁.2
  · exact hz _
  · exact h₂.2
  · exact (axle_eval _ _ _).trans e₁
  · exact h₂.1
  · exact hz _
  · exact h₃.1
  · exact h₃.2
  exact (axle_eval _ _ _).trans e₂

/-- Integer test word from the factorially scaled quartet axes. -/
abbrev instrument (y : Quartet) (i : Fin 3) : Four ℤ :=
  let f : Vec ℤ := fun j =>
    ((((col i).factorial : F) / frameDet y * axes y i j).val : ℤ)
  (-total f,f)

theorem instrument_flat (y : Quartet) (i : Fin 3) : mass4 (instrument y i) = 0 := by
  simp only [mass4,total,act,zOnes,one_mul,neg_add_cancel]

theorem instrument_read (y : Quartet) (i : Fin 3) (n : ℕ) :
    measure4 y (instrument y i) n =
      ((col i).factorial : F) / frameDet y * act (steps y n) (axes y i) := by
  simp only [measure4,total,Int.cast_neg,Int.cast_add,Int.cast_natCast,
    ZMod.natCast_zmod_val,act,steps]
  ring

theorem instrument_filter (hy : Separated y) : FilterRows y (instrument y) := by
  intro i
  refine ⟨instrument_flat y i,fun n hn => ?_⟩
  rw [instrument_read,axes_read y i hn]
  split
  · exact div_mul_cancel₀ _ (frame_unit hy)
  exact mul_zero _

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
