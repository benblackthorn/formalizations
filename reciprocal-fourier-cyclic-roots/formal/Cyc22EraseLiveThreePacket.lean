module

public import Cyc22EraseLiveThreePressure

public section

/- Integral arithmetic for the signed compressed equation. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree
open scoped BigOperators Classical
open Split.Dyad
open First (Packet value shift dot flat)

/-- Cyclic convolution on the eleven-residue packet axis. -/
@[expose] def times (a b : Packet) : Packet :=
  fun t => ∑ j : Axis, a j * b (t-j)

/-- Coefficientwise sum of packets over the specified subset. -/
@[expose] def gather (S : Finset Axis) (a : Axis → Packet) : Packet :=
  fun t => ∑ j ∈ S, a j t

theorem add (q : ℂ) (a b : Packet) :
    value q (a+b) = value q a + value q b := by
  simp only [value,Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib]

theorem sub (q : ℂ) (a b : Packet) :
    value q (a-b) = value q a - value q b := by
  simp only [value,Pi.sub_apply,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]

theorem scale (q : ℂ) (k : ℤ) (a : Packet) :
    value q (fun t => k * a t) = (k : ℂ) * value q a := by
  simp only [value,Int.cast_mul,mul_assoc,Finset.mul_sum]

theorem single (q : ℂ) (j : Axis) : value q (dot j) = chi q j := by
  unfold value dot
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ h
    simp [h]
  · simp

theorem together (q : ℂ) (S : Finset Axis) (a : Axis → Packet) :
    value q (gather S a) = ∑ j ∈ S, value q (a j) := by
  unfold value gather
  simp only [Int.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem multiply {q : ℂ} (hq : IsPrimitiveRoot q 22) (a b : Packet) :
    value q (times a b) = value q a * value q b := by
  calc
    _ = ∑ j : Axis, (a j : ℂ) * value q (shift j b) := by
      unfold value times shift
      simp only [Int.cast_sum,Int.cast_mul,Finset.sum_mul,Finset.mul_sum,mul_assoc]
      rw [Finset.sum_comm]
    _ = _ := by
      change _ = (∑ j : Axis, (a j : ℂ) * chi q j) * value q b
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [First.value_shift hq,mul_assoc]

theorem cross {q : ℂ} (hq : IsPrimitiveRoot q 22) (p : Dyad) (x y : Axis) :
    value q (Triple.cross p x y) =
      chi q (p.1*x)*chi q (p.2*y) - chi q (p.1*y)*chi q (p.2*x) := by
  rw [Triple.cross,sub,single,single,chi_add hq,chi_add hq]

theorem tone {q : ℂ} (hq : IsPrimitiveRoot q 22) (p : Dyad) (t : Triad) (x : Axis) :
    value q (Triple.keyWave p t x) =
      chi q (x*t.1) * value q (Triple.cross p t.2.1 t.2.2) +
      chi q (x*t.2.1) * value q (Triple.cross p t.2.2 t.1) +
      chi q (x*t.2.2) * value q (Triple.cross p t.1 t.2.1) := by
  rw [Triple.keyWave,add,add,First.value_shift hq,First.value_shift hq,First.value_shift hq]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree
end
