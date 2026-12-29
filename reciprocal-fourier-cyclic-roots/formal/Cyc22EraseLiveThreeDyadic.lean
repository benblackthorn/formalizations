module

public import Cyc22EraseLiveThreeZeroSignal

public section

/- The remaining arm has repeated key 0, omitted key 1. The base
   columns are literal constants on (0,x,y) and (0,1−x,1−y). -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
open scoped BigOperators Classical
open Moment Lifts
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Triple with zero followed by the two selected residues. -/
@[expose] def L (x y : Axis) : Triad := (0,x,y)
/-- Triple with zero followed by the two reflected residues. -/
@[expose] def H (x y : Axis) : Triad := (0,1-x,1-y)

/-- Double sum weighted by the paired difference products. -/
@[expose] def bill (M : Finset Axis) (g : Axis → Axis → Axis) : Axis :=
  ∑ x ∈ M, ∑ y ∈ M, scale0 (L x y) (H x y) * g x y

/-- Constant-weight part of the mixed sum. -/
@[expose] def leading (M : Finset Axis) := bill M (fun _ _ => 1)
/-- Mixed sum weighted by the sum of the two residues. -/
@[expose] def drift (M : Finset Axis) := bill M (fun x y => x+y)

theorem distribute (M : Finset Axis) (a b : Axis) (f g : Axis → Axis → Axis) :
    bill M (fun x y => f x y * a + g x y * b) = bill M f * a + bill M g * b := by
  simp only [bill,mul_add,← mul_assoc,Finset.sum_add_distrib,Finset.sum_mul]

variable {M : Finset Axis} {t s : Triad}

theorem charge (n : ℕ) (a : Axis) (g : Axis → Axis → Axis)
    (st : Separate t) (ss : Separate s)
    (zero : m n (frame M t s) = 0) (unit : a ≠ 0)
    (eq : ∀ x y, m n (blade (L x y) (H x y) t s) =
      a*scale0 t s*(scale0 (L x y) (H x y)*g x y)) : bill M g = 0 := by
  have u : a*scale0 t s ≠ 0 :=
    mul_ne_zero unit (mul_ne_zero (delta_ne st) (delta_ne ss))
  apply mul_left_cancel₀ u
  rw [mul_zero,← zero]
  simp only [frame,merge,bill,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  exact (eq x y).symm

/-- Mixed moment conditions from degrees six through ten. -/
structure Checked (M : Finset Axis) (t s : Triad) : Prop where
  sixth : leading M = 0
  seventh : drift M = 0 ∨ mass t = mass s
  eighth : bill M (fun x y => probe8 (L x y) (H x y) t s) = 0
  ninth : bill M (fun x y => probe9 (L x y) (H x y) t s) = 0
  tenth : bill M (fun x y => probe10 (L x y) (H x y) t s) = 0

theorem verified (st : Separate t) (ss : Separate s)
    (z : ∀ n, m n (frame M t s)=0) : Checked M t s := by
  have a : leading M = 0 := by
    refine charge 6 180 _ st ss (z 6) (by decide) ?_
    intro x y
    rw [(Mix.initial _ _ _ _).1,mul_one]
  have b := charge 7 420 (fun x y => (x+y)*(mass t-mass s)+1*(2*mass s))
    st ss (z 7) (by decide) (by
      intro x y
      rw [(Mix.initial _ _ _ _).2]
      have e : mass (L x y)*mass t + mass (H x y)*mass s =
          (x+y)*(mass t-mass s)+1*(2*mass s) := by
        simp only [L,H,mass]; ring
      rw [e])
  rw [distribute] at b
  change drift M * (mass t-mass s) + leading M * (2*mass s)=0 at b
  rw [a,zero_mul,add_zero] at b
  exact ⟨a,(mul_eq_zero.mp b).elim Or.inl (fun k => Or.inr (sub_eq_zero.mp k)),
    charge 8 (-840) _ st ss (z 8) (by decide) (fun x y => (high_free _ _ _ _).1),
    charge 9 756 _ st ss (z 9) (by decide) (fun x y => (high_free _ _ _ _).2.1),
    charge 10 1260 _ st ss (z 10) (by decide) (fun x y => (high_free _ _ _ _).2.2)⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
end
