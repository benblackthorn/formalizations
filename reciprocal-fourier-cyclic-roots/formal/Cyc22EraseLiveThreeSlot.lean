module

public import Cyc22EraseLiveThreeBlades

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

/- a=false: z=w₁, X=1, B=W₀ and D=11w₀.
   a=true:  z=H₀, X=0, B=22h₁ and D=−11H₁. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Probe
open scoped BigOperators Classical
open Split.Dyad

/-- Negation of a residue when the orientation bit is set. -/
@[expose] def hand (a : Bool) (x : Axis) := if a then -x else x
/-- Chosen reference position among zero and one. -/
@[expose] def slot (a : Bool) : Axis := if a then 0 else 1
/-- Position complementary to the orientation slot. -/
@[expose] def other (a : Bool) : Axis := if a then 1 else 0
/-- Line transform evaluated at the oriented key. -/
@[expose] def core (q : ℂ) (a : Bool) (f : Axis → ℂ) (x : Axis) := beam q f (hand a x)

/-- Doubled values on the selected set with an extra value at the reference slot. -/
@[expose] def coat (a : Bool) (M : Finset Axis) (U : Axis → ℂ) (b : ℂ) (x : Axis) : ℂ :=
  (if x ∈ M then 2 * U x else 0) + (if x = slot a then b else 0)

/-- Doubled sum of translated rays minus eleven times the point form. -/
@[expose] def raw (a : Bool) (M : Finset Axis) (j : Axis) : Form :=
  mult 2 (collect M (fun x => spin (-(hand a j)*x) (ray (hand a x)))) -
  mult 11 (spot j)

variable {q : ℂ} {f B D : Axis → ℂ} {a : Bool} {M : Finset Axis} {b : ℂ} {y : Axis}

theorem spread (q : ℂ) (a : Bool) (M : Finset Axis) (U : Axis → ℂ) (b : ℂ) (k : Axis) :
    beam q (coat a M U b) k =
      2 * (∑ x ∈ M, chi q (k*x)*U x) + chi q (k*slot a)*b := by
  unfold beam coat
  simp only [mul_add,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    calc
      _ = ∑ x ∈ M, chi q (k*x) * (if x ∈ M then 2*U x else 0) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro x _ hx
        rw [ite_eq_right hx,mul_zero]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [ite_eq_left hx]
        ring
  · rw [Finset.sum_eq_single (slot a)]
    · rw [ite_eq_left rfl]
    · intro x _ hx
      rw [ite_eq_right hx,mul_zero]
    · simp

theorem raw_act (hq : IsPrimitiveRoot q 22) (f : Axis → ℂ)
    (a : Bool) (M : Finset Axis) (j : Axis) :
    act q f (raw a M j) =
      2 * (∑ x ∈ M, chi q (-(hand a j)*x) * core q a f x) - 11*f j := by
  simp only [raw,act_sub,act_mult,act_collect,act_spin hq,act_ray,act_spot,core]
  norm_num

theorem read_raw (hq : IsPrimitiveRoot q 22) (slots : B = coat a M (core q a f) b)
    (eq : ∀ j, D j = beam q B (-(hand a j)) - 11*f j) (j : Axis) :
    D j = act q f (raw a M j) + chi q (-(hand a j)*slot a) * b := by
  rw [eq,slots,spread,raw_act hq]
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Probe
end
