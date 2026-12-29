module

public import Cyc22EraseLiveThreePacket

public section

/- Proportionality without an assumed nonzero cofactor. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree
open scoped BigOperators Classical
open Split.Dyad
open First (value)

/-- Pairwise distinctness of the entries of a triad. -/
@[expose] def Separate (t : Triad) : Prop :=
  t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

/-- Vanishing of the function off the three selected positions. -/
@[expose] def Off (t : Triad) (f : Axis → ℂ) : Prop :=
  ∀ j, j ∉ Triple.triple t → f j = 0

/-- Character value of the packet cross difference at the last two positions. -/
@[expose] def minor (q : ℂ) (p : Dyad) (t : Triad) : ℂ :=
  value q (Triple.cross p t.2.1 t.2.2)

variable {q : ℂ} {f : Axis → ℂ} {t : Triad} {p : Dyad}

theorem beam_three (q : ℂ) (sep : Separate t) (off : Off t f) (x : Axis) :
    beam q f x =
      chi q (x*t.1)*f t.1 + chi q (x*t.2.1)*f t.2.1 + chi q (x*t.2.2)*f t.2.2 := by
  have a : t.1 ∉ ({t.2.1,t.2.2} : Finset Axis) := by simp [sep.1,sep.2.1]
  have b : t.2.1 ∉ ({t.2.2} : Finset Axis) := by simp [sep.2.2]
  calc
    _ = ∑ j ∈ Triple.triple t, chi q (x*j) * f j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      rw [off j hj,mul_zero]
    _ = _ := by
      rw [Triple.triple,Finset.sum_insert a,Finset.sum_insert b,Finset.sum_singleton,add_assoc]

theorem three_coeff {a b c d e g x y z : ℂ}
    (one : a*x+b*y+c*z = 0) (two : d*x+e*y+g*z = 0) :
    (b*g-c*e)*y = x*(c*d-a*g) ∧ (b*g-c*e)*z = x*(a*e-b*d) := by
  constructor
  · calc
      _ = x*(c*d-a*g) + g*(a*x+b*y+c*z) - c*(d*x+e*y+g*z) := by ring
      _ = _ := by rw [one,two]; ring
  · calc
      _ = x*(a*e-b*d) + b*(d*x+e*y+g*z) - e*(a*x+b*y+c*z) := by ring
      _ = _ := by rw [one,two]; ring

theorem scale_two (hq : IsPrimitiveRoot q 22) (sep : Separate t) (off : Off t f)
    (one : beam q f p.1 = 0) (two : beam q f p.2 = 0) :
    minor q p t * f t.2.1 = f t.1 * value q (Triple.cross p t.2.2 t.1) ∧
    minor q p t * f t.2.2 = f t.1 * value q (Triple.cross p t.1 t.2.1) := by
  rw [beam_three q sep off] at one two
  simp only [minor,cross hq]
  exact three_coeff one two

theorem scale_seed (hq : IsPrimitiveRoot q 22) (sep : Separate t) (off : Off t f)
    (one : beam q f p.1 = 0) (two : beam q f p.2 = 0) (j : Axis) :
    minor q p t * f j = f t.1 * value q (Triple.seed p t j) := by
  have e := scale_two (p := p) hq sep off one two
  unfold Triple.seed
  by_cases a : j = t.1
  · rw [ite_eq_left a,a,minor,mul_comm]
  rw [ite_eq_right a]
  by_cases b : j = t.2.1
  · rw [ite_eq_left b,b]
    exact e.1
  rw [ite_eq_right b]
  by_cases c : j = t.2.2
  · rw [ite_eq_left c,c]
    exact e.2
  have bad : j ∉ Triple.triple t := by simp [Triple.triple,a,b,c]
  rw [ite_eq_right c,off j bad]
  simp [value]

theorem scale_beam (hq : IsPrimitiveRoot q 22) (sep : Separate t) (off : Off t f)
    (one : beam q f p.1 = 0) (two : beam q f p.2 = 0) (x : Axis) :
    minor q p t * beam q f x = f t.1 * value q (Triple.keyWave p t x) := by
  have e := scale_two (p := p) hq sep off one two
  rw [tone hq,beam_three q sep off]
  calc
    _ = chi q (x*t.1)*(f t.1 * minor q p t) +
        chi q (x*t.2.1)*(minor q p t * f t.2.1) +
        chi q (x*t.2.2)*(minor q p t * f t.2.2) := by ring
    _ = _ := by rw [e.1,e.2,minor]; ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree
end
