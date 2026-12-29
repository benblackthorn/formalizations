module

public import Cyc22EraseLiveThreeHankel

public section

/- The complete determinant never forces disjointness; use only its
   two reflected alternants and the labelled physical vanishing. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
open scoped BigOperators Classical
open Moment Lifts
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Negation of the three entries for the reflected moment calculation. -/
@[expose] def rev (l : Triad) := Lifts.reflected l.1 l.2.1 l.2.2
theorem mirrored (l : Triad) :
    scale0 l (rev l) = -Moment.delta l^2 ∧ mass (rev l) = -mass l ∧
    mass2 (rev l) = mass2 l ∧ mass3 (rev l) = -mass3 l := by
  simp only [scale0,Moment.delta,mass,mass2,mass3,rev,Lifts.reflected]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem fifth_zero {t s : Triad} (eq : mass t=mass s) (l : Triad) :
    d1 l (rev l) t s = 0 := by rw [d1,mean,mean,eq,(mirrored l).2.1]; ring

variable {M : Finset Axis} {t s : Triad}

theorem take_score (van : ∀ n, m n (body M t s) = 0)
    (n : ℕ) (a : Axis) (g : Triad → Axis)
    (read : ∀ l, m n (blade l (rev l) t s) = a * (Moment.delta l^2*g l)) :
    a * score M g = 0 := by
  have eq := van n
  simp only [body,merge] at eq
  rw [← eq]
  simp only [score,cube,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  exact (read (x,y,z)).symm

theorem zero_score (st : Separate t) (ss : Separate s)
    (van : ∀ n, m n (body M t s) = 0) :
    score M (fun _ => 1) = 0 := by
  have ne : -180 * scale0 t s ≠ 0 :=
    mul_ne_zero (by decide) (mul_ne_zero (delta_ne st) (delta_ne ss))
  refine (mul_eq_zero.mp ?_).resolve_left ne
  refine take_score van 6 _ _ (fun l => ?_)
  rw [(Mix.initial _ _ _ _).1,(mirrored l).1]
  ring

theorem high_scores (st : Separate t) (ss : Separate s)
    (van : ∀ n, m n (body M t s) = 0)
    (h : score M mass ≠ 0 ∧ score M mass2 ≠ 0 ∧ score M mass3 ≠ 0) :
    e2 (core t) + e2 (core s)=0 ∧ e3 (core t) - e3 (core s)=0 := by
  have unit (a : Axis) (e : a ≠ 0) : a * scale0 t s ≠ 0 :=
    mul_ne_zero e (mul_ne_zero (delta_ne st) (delta_ne ss))
  have eq : mass t = mass s := by
    apply sub_eq_zero.mp
    refine (mul_eq_zero.mp ?_).resolve_left (unit (-420) (by decide))
    refine (mul_eq_zero.mp ?_).resolve_right h.1
    refine take_score van 7 _ _ (fun l => ?_)
    rw [(Mix.initial _ _ _ _).2,(mirrored l).1,(mirrored l).2.1]
    ring
  constructor
  · refine (mul_eq_zero.mp ?_).resolve_left (unit 840 (by decide))
    refine (mul_eq_zero.mp ?_).resolve_right h.2.1
    refine take_score van 8 _ _ (fun l => ?_)
    rw [(high_free _ _ _ _).1,(mirrored l).1,probe8,fifth_zero eq,d2,(mirrored l).2.2.1]
    ring
  refine (mul_eq_zero.mp ?_).resolve_left (unit (-756) (by decide))
  refine (mul_eq_zero.mp ?_).resolve_right h.2.2
  refine take_score van 9 _ _ (fun l => ?_)
  rw [(high_free _ _ _ _).2.1,(mirrored l).1,probe9,fifth_zero eq,d3,(mirrored l).2.2.2]
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
end
