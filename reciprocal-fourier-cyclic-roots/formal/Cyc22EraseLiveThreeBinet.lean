module

public import Cyc22EraseLiveThreeDebt

public section

/- Ordered row triples are intentional; the factor six is retained.
   The two constant terms in a smaller minor give a factor two. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Lifts
open scoped BigOperators Classical

variable {F : Type} [CommRing F]

/-- Sum of products of two indexed families over their shared key. -/
@[expose] def combine (M : Finset Axis) (f g : Axis → Axis → F) (j i : Axis) :=
  ∑ x ∈ M, f x j * g x i

/-- Triple sum over three independent choices from the same residue set. -/
@[expose] def cube (M : Finset Axis) (k : Axis → Axis → Axis → F) :=
  ∑ x ∈ M, ∑ y ∈ M, ∑ z ∈ M, k x y z

theorem break3 (M : Finset Axis) (a b c : Axis → F) :
    cube M (fun x y z => a x*b y*c z) =
    (∑ x ∈ M, a x)*(∑ y ∈ M, b y)*(∑ z ∈ M, c z) := by
  unfold cube
  simp only [← Finset.sum_mul,← Finset.mul_sum,mul_assoc]

theorem block (M : Finset Axis) (f g : Axis → Axis → F) (t : Triad) (a b c : Axis) :
    cube M (fun x y z => f x a*f y b*f z c * minor t (x,y,z) g) =
      minor t (a,b,c) (combine M f g) := by
  let k (i j l : Axis) (x y z : Axis) :=
    (f x a*g x i)*(f y b*g y j)*(f z c*g z l)
  have val (i j l : Axis) : cube M (k i j l) =
      combine M f g a i * combine M f g b j * combine M f g c l :=
    break3 M (fun x => f x a*g x i) (fun y => f y b*g y j) (fun z => f z c*g z l)
  calc
    _ = (cube M (k t.2.1 t.2.2 t.1) - cube M (k t.2.2 t.2.1 t.1)) +
        (cube M (k t.2.2 t.1 t.2.1) - cube M (k t.1 t.2.2 t.2.1)) +
        (cube M (k t.1 t.2.1 t.2.2) - cube M (k t.2.1 t.1 t.2.2)) := by
      simp only [cube,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro z _
      simp only [k,minor]
      ring
    _ = _ := by simp only [val,minor]; ring

theorem binet3 (M : Finset Axis) (f g : Axis → Axis → F) (s t : Triad) :
    cube M (fun x y z => minor t (x,y,z) g * minor s (x,y,z) f) =
      6 * minor t s (combine M f g) := by
  let k (i j l : Axis) (x y z : Axis) :=
    f x i*f y j*f z l * minor t (x,y,z) g
  have val (i j l : Axis) : cube M (k i j l) =
      minor t (i,j,l) (combine M f g) := block M f g t i j l
  calc
    _ = (cube M (k s.2.1 s.2.2 s.1) - cube M (k s.2.2 s.2.1 s.1)) +
        (cube M (k s.2.2 s.1 s.2.1) - cube M (k s.1 s.2.2 s.2.1)) +
        (cube M (k s.1 s.2.1 s.2.2) - cube M (k s.2.1 s.1 s.2.2)) := by
      simp only [cube,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro z _
      unfold k
      generalize minor t (x,y,z) g = d
      simp only [minor]
      ring
    _ = _ := by simp only [val,minor]; ring

/-- Minor on the last two entries of each triad. -/
@[expose] def strip {R : Type} [CommRing R] (t s : Triad) (k : Axis → Axis → R) :=
  k s.2.1 t.2.1*k s.2.2 t.2.2 - k s.2.1 t.2.2*k s.2.2 t.2.1

/-- Alternating two-column product at the last two triad positions. -/
@[expose] def chord (f : Axis → Axis → F) (s : Triad) (x y : Axis) :=
  f x s.2.1*f y s.2.2 - f x s.2.2*f y s.2.1

theorem binet2 (M : Finset Axis) (f g : Axis → Axis → F) (s t : Triad) :
    (∑ x ∈ M, ∑ y ∈ M, chord g t x y * chord f s x y) =
    2 * strip t s (combine M f g) := by
  let k (i j a b : Axis) (x y : Axis) := (f x a*g x i)*(f y b*g y j)
  have val (i j a b : Axis) :
      (∑ x ∈ M, ∑ y ∈ M, k i j a b x y) = combine M f g a i * combine M f g b j := by
    simp only [combine,k,← Finset.sum_mul,← Finset.mul_sum]
  calc
    _ = (∑ x ∈ M, ∑ y ∈ M, k t.2.1 t.2.2 s.2.1 s.2.2 x y) -
        (∑ x ∈ M, ∑ y ∈ M, k t.2.1 t.2.2 s.2.2 s.2.1 x y) -
        (∑ x ∈ M, ∑ y ∈ M, k t.2.2 t.2.1 s.2.1 s.2.2 x y) +
        (∑ x ∈ M, ∑ y ∈ M, k t.2.2 t.2.1 s.2.2 s.2.1 x y) := by
      simp only [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      unfold chord k
      ring
    _ = _ := by simp only [val,strip]; ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Lifts
end
