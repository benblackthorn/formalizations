module

import Cyc22EraseLiveArm
public import Cyc22EraseLiveThreeTable

public section

/- Linear functionals of three supported coefficients. Forms themselves
   use the exact integral cyclic ring, not the chosen complex root. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Probe
open scoped BigOperators Classical
open First (Packet value shift dot flat)
open Split.Dyad

/-- Family of packets indexed by the eleven residues. -/
abbrev Form := Axis → Packet

/-- Action of the evaluated packet coefficients on a complex input. -/
@[expose] def act (q : ℂ) (f : Axis → ℂ) (u : Form) : ℂ :=
  ∑ j : Axis, value q (u j) * f j

/-- Form supported at one index with the origin packet there. -/
@[expose] def spot (a : Axis) : Form := fun j => if j = a then dot 0 else 0
/-- Form whose packet at each key is a mass at the product with a. -/
@[expose] def ray (a : Axis) : Form := fun j => dot (a*j)
/-- Common translation of all packets in a form. -/
@[expose] def spin (x : Axis) (u : Form) : Form := fun j => shift x (u j)
/-- Common integer scaling of all packets in a form. -/
@[expose] def mult (n : ℤ) (u : Form) : Form := fun j k => n * u j k
/-- Sum of a family of forms over a finite residue set. -/
@[expose] def collect (S : Finset Axis) (g : Axis → Form) : Form :=
  fun j => gather S (fun x => g x j)

variable {q : ℂ}

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
  renaming chi_zero → axis_zero

theorem cancel_spin (hq : IsPrimitiveRoot q 22) (x : Axis) :
    chi q x * chi q (-x) = 1 := by
  rw [← chi_add hq,add_neg_cancel,axis_zero]

theorem act_sub (q : ℂ) (f : Axis → ℂ) (u v : Form) :
    act q f (u - v) = act q f u - act q f v := by
  simp only [act,Pi.sub_apply,sub,sub_mul,Finset.sum_sub_distrib]

theorem act_mult (q : ℂ) (f : Axis → ℂ) (n : ℤ) (u : Form) :
    act q f (mult n u) = (n : ℂ) * act q f u := by
  unfold act mult
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [scale,mul_assoc]

theorem act_spot (q : ℂ) (f : Axis → ℂ) (a : Axis) :
    act q f (spot a) = f a := by
  unfold act spot
  rw [Finset.sum_eq_single a]
  · rw [ite_eq_left rfl,single,axis_zero,one_mul]
  · intro j _ ne
    rw [ite_eq_right ne]
    simp [value]
  · simp

theorem act_ray (q : ℂ) (f : Axis → ℂ) (a : Axis) :
    act q f (ray a) = beam q f a := by
  simp only [act,ray,single,beam]

theorem act_spin (hq : IsPrimitiveRoot q 22) (f : Axis → ℂ) (a : Axis) (u : Form) :
    act q f (spin a u) = chi q a * act q f u := by
  simp only [act,spin,First.value_shift hq,mul_assoc,Finset.mul_sum]

theorem act_collect (q : ℂ) (f : Axis → ℂ) (S : Finset Axis) (g : Axis → Form) :
    act q f (collect S g) = ∑ x ∈ S, act q f (g x) := by
  simp only [act,collect,together,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem three (q : ℂ) {t : Triad} {f : Axis → ℂ}
    (sep : Separate t) (off : Off t f) (u : Form) :
    act q f u = value q (u t.1)*f t.1 + value q (u t.2.1)*f t.2.1 +
      value q (u t.2.2)*f t.2.2 := by
  have a : t.1 ∉ ({t.2.1,t.2.2} : Finset Axis) := by simp [sep.1,sep.2.1]
  have b : t.2.1 ∉ ({t.2.2} : Finset Axis) := by simp [sep.2.2]
  calc
    _ = ∑ j ∈ Triple.triple t, value q (u j)*f j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ out
      rw [off j out,mul_zero]
    _ = _ := by
      rw [Triple.triple,Finset.sum_insert a,Finset.sum_insert b,Finset.sum_singleton,add_assoc]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Probe
end
