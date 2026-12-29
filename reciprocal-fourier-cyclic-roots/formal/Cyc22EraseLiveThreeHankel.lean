module

public import Cyc22EraseLiveThreeDigitsHigh

public section

/- Reuse the ordered Cauchy–Binet identity now over eleven keys. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
open scoped BigOperators Classical
open Moment Lifts

/-- Residue power indexed by the natural representative of a key. -/
@[expose] def powers (x j : Axis) : Axis := x^j.val
/-- Minor of the power moment matrix with column exponents zero, one and two. -/
@[expose] def grid (M : Finset Axis) (t : Triad) :=
  Lifts.minor t (0,1,2) (combine M powers powers)
/-- Triple sum weighted by the squared Vandermonde product. -/
@[expose] def score (M : Finset Axis) (g : Triad → Axis) :=
  cube M (fun x y z => Moment.delta (x,y,z)^2*g (x,y,z))

theorem start (l : Triad) : Lifts.minor (0,1,2) l powers = Moment.delta l := by
  simp only [Lifts.minor,powers,Moment.delta,show (0:Axis).val=0 by decide,
    show (1:Axis).val=1 by decide,show (2:Axis).val=2 by decide]
  ring

theorem power_one (l : Triad) : Lifts.minor (0,1,3) l powers = Moment.delta l * mass l := by
  simp only [Lifts.minor,powers,Moment.delta,mass,show (0:Axis).val=0 by decide,
    show (1:Axis).val=1 by decide,show (3:Axis).val=3 by decide]
  ring

theorem power_two (l : Triad) :
    Lifts.minor (0,1,4) l powers - 2*Lifts.minor (0,2,3) l powers = Moment.delta l * mass2 l := by
  simp only [Lifts.minor,powers,Moment.delta,mass2,show (0:Axis).val=0 by decide,
    show (1:Axis).val=1 by decide,show (2:Axis).val=2 by decide,
    show (3:Axis).val=3 by decide,show (4:Axis).val=4 by decide]
  ring

theorem power_three (l : Triad) :
    2*Lifts.minor (0,1,5) l powers - 5*Lifts.minor (0,2,4) l powers +
      20*Lifts.minor (1,2,3) l powers = Moment.delta l * mass3 l := by
  simp only [Lifts.minor,powers,Moment.delta,mass3,show (0:Axis).val=0 by decide,
    show (1:Axis).val=1 by decide,show (2:Axis).val=2 by decide,
    show (3:Axis).val=3 by decide,show (4:Axis).val=4 by decide,
    show (5:Axis).val=5 by decide]
  ring

theorem agrees (M : Finset Axis) (f g : Axis → Axis → Axis → Axis)
    (h : ∀ x y z, f x y z = g x y z) : cube M f = cube M g := by
  have u : f = g := by funext x y z; exact h x y z
  rw [u]

theorem score_list (M : Finset Axis) :
    score M (fun _ => 1) = 6 * grid M (0,1,2) ∧
    score M mass = 6 * grid M (0,1,3) ∧
    score M mass2 = 6 * (grid M (0,1,4) - 2*grid M (0,2,3)) ∧
    score M mass3 = 6 * (2*grid M (0,1,5) - 5*grid M (0,2,4) + 20*grid M (1,2,3)) := by
  let k (t : Triad) (x y z : Axis) :=
    Lifts.minor t (x,y,z) powers * Lifts.minor (0,1,2) (x,y,z) powers
  have slot (t : Triad) : cube M (k t) = 6 * grid M t := binet3 M powers powers (0,1,2) t
  refine ⟨?_,?_,?_,?_⟩
  · rw [← slot]
    apply agrees
    intro x y z
    simp only [k,start]; ring
  · rw [← slot]
    apply agrees
    intro x y z
    simp only [k,start,power_one]; ring
  · calc
      _ = cube M (k (0,1,4)) - 2 * cube M (k (0,2,3)) := by
        simp only [score,cube,Finset.mul_sum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        apply Finset.sum_congr rfl
        intro z _
        simp only [k,start]
        rw [sq,mul_assoc,← power_two]
        ring
      _ = _ := by rw [slot,slot]; ring
  calc
    _ = 2*cube M (k (0,1,5)) - 5*cube M (k (0,2,4)) + 20*cube M (k (1,2,3)) := by
      simp only [score,cube,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro z _
      simp only [k,start]
      rw [sq,mul_assoc,← power_three]
      ring
    _ = _ := by rw [slot,slot,slot]; ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
end
