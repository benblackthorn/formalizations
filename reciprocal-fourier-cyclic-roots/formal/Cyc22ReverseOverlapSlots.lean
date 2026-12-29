module

public import Cyc22ReverseOverlapBorder
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Order the actual finite sets by arbitrary bijections, keeping the inverse readback explicit. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve

attribute [local instance] primeFact

/-- An order on the literal key set, not a choice of representative modulo any action. -/
abbrev Order (S : Keys) (n : ℕ) := Fin n ≃ ↥S

/-- The actual residue at each numbered position. -/
@[expose] def key {S : Keys} {n : ℕ} (d : Order S n) (i : Fin n) : F := (d i).val

theorem key_injective {S : Keys} {n : ℕ} (d : Order S n) : Function.Injective (key d) :=
  fun _ _ eq => d.injective (Subtype.ext eq)

theorem key_sum {L : Type} [AddCommMonoid L] {S : Keys} {n : ℕ} (d : Order S n) (f : F → L) :
    (∑ i, f (key d i)) = ∑ x ∈ S, f x := by
  calc
    _ = ∑ x : ↥S, f x.val := Equiv.sum_comp d (fun x : ↥S => f x.val)
    _ = _ := by rw [Finset.sum_coe_sort]

variable {q : C22ProjectiveRoot} {R S C D : Keys} {P a : Signal} {b : ℂ}

theorem Border.ordered (z : Border q R S C D P a b) (e : Order Cᶜ 4) (x : F) :
    (∑ j, a (key e j) * phase q (-(x * key e j))) = P x := by
  rw [z.inverse x]
  exact key_sum e (fun w => a w * phase q (-(x * w)))

theorem Border.coefficients_ne (z : Border q R S C D P a b) (e : Order Cᶜ 4) :
    (fun j => a (key e j)) ≠ 0 := by
  intro dead
  have void (j : Fin 4) : a (key e j) = 0 := congrFun dead j
  apply z.live
  funext x
  rw [← z.ordered e x]
  simp only [void, zero_mul, Finset.sum_const_zero, Pi.zero_apply]

theorem Border.diagonal (z : Border q R S C D P a b) (t : F) :
    (∑ w ∈ Cᶜ, (if w = t then (1 : ℂ) else 0) * a w) = a t := by
  rw [Finset.sum_eq_single t]
  · simp
  · intro w _ n
    rw [ite_eq_right n, zero_mul]
  · intro n
    have h : t ∈ C := by
      by_contra bad
      exact n (Finset.mem_compl.mpr bad)
    rw [z.away t h, mul_zero]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Common
