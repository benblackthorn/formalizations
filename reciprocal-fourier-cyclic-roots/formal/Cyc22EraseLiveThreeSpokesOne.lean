module

import Cyc22EraseLiveArm
public import Cyc22EraseLiveThreeSpokes

public section

/- One repeated key and one omitted key. Multiply by χ(j) on the
   original first arm, then subtract the first row and first column. -/
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveTwo
  renaming chi_zero → axis_zero
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Lifts
open scoped BigOperators Classical
open First (Packet value)
open Split.Dyad

/-- Sum of paired wave convolutions with first coordinates zero. -/
@[expose] def frame (M : Finset Axis) (t s : Triad) : Packet :=
  gather M (fun x => gather M (fun y => blade (0,x,y) (0,1-x,1-y) t s))

/-- Character entry relative to the selected reference column. -/
@[expose] def bend (q : ℂ) (p : Axis) (x i : Axis) := table q x i - table q x p
/-- Centered character entry at the reflected row. -/
@[expose] def turnBend (q : ℂ) (p : Axis) (x i : Axis) := bend q p (1-x) i

/-- Double difference based at the first coordinates of two triads. -/
@[expose] def rectangleDiff {R : Type} [CommRing R] (t s : Triad) (k : Axis → Axis → R)
  (j i : Axis) :=
  (k j i - k s.1 i) - (k j t.1 - k s.1 t.1)

/-- Character modulation of the evaluated raw probe. -/
@[expose] def turn (q : ℂ) (M : Finset Axis) (j i : Axis) :=
  chi q j * value q (Probe.raw false M j i)
/-- Kronecker delta on the two supplied positions. -/
@[expose] def pin (j i : Axis) : ℤ := if i=j then 1 else 0

variable {q : ℂ}

theorem bent (hq : IsPrimitiveRoot q 22) (t : Triad) (x y : Axis) :
    value q (Triple.keyWave (x,y) t 0) = chord (bend q t.1) t x y := by
  rw [tone hq]
  simp only [zero_mul,axis_zero,cross hq,chord,bend,table]
  ring

theorem ordered_frame (hq : IsPrimitiveRoot q 22) (M : Finset Axis) (t s : Triad) :
    value q (frame M t s) =
      2*strip t s (combine M (turnBend q s.1) (bend q t.1)) := by
  rw [← binet2]
  simp only [frame,together,blade,multiply hq,bent hq]; rfl

theorem seat_entry (hq : IsPrimitiveRoot q 22) (M : Finset Axis) (j i : Axis) :
    Tag q (turn q M j i)
      (2 * ∑ x ∈ M, table q (1-x) j * table q x i)
      (2*(M.card:ℤ) - 11*pin j i) (2*(M.card:ℤ)) := by
  have h := (entry hq M j i).turn hq j
  have e : chi q j * (2*Half.summed q false M j i) =
      2 * ∑ x ∈ M, table q (1-x) j * table q x i := by
    rw [mul_left_comm,Half.summed,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    change chi q j * chi q (x*(i-j)) = chi q ((1-x)*j)*chi q (x*i)
    rw [← chi_add hq,← chi_add hq,show j+x*(i-j)=(1-x)*j+x*i by ring]
  rw [e] at h
  exact h

theorem pair_entry (hq : IsPrimitiveRoot q 22) (M : Finset Axis) (t s : Triad) (j i : Axis) :
    Tag q (rectangleDiff t s (turn q M) j i)
      (2 * combine M (turnBend q s.1) (bend q t.1) j i)
      (-11 * rectangleDiff t s pin j i) 0 := by
  have h := ((seat_entry hq M j i).minus (seat_entry hq M s.1 i)).minus
    ((seat_entry hq M j t.1).minus (seat_entry hq M s.1 t.1))
  have e : (2 * ∑ x ∈ M, table q (1-x) j * table q x i) -
      (2 * ∑ x ∈ M, table q (1-x) s.1 * table q x i) -
      ((2 * ∑ x ∈ M, table q (1-x) j * table q x t.1) -
       (2 * ∑ x ∈ M, table q (1-x) s.1 * table q x t.1)) =
      2 * combine M (turnBend q s.1) (bend q t.1) j i := by
    simp only [← mul_sub,← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    unfold turnBend bend
    ring
  have d : 2*(M.card:ℤ) - 11*pin j i - (2*(M.card:ℤ) - 11*pin s.1 i) -
      (2*(M.card:ℤ) - 11*pin j t.1 - (2*(M.card:ℤ) - 11*pin s.1 t.1)) =
      -11 * rectangleDiff t s pin j i := by unfold rectangleDiff; ring
  rw [e,d] at h
  simp only [sub_self] at h
  exact h

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Lifts
end
