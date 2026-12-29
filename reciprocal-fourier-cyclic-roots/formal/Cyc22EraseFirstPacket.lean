module

public import Cyc22DigitsLabelCentralFlatVector
import Cyc22Shared93Phase
public import Cyc22EraseSplitTrace
public import Cyc22EraseDihedralRows

public section

open Cyc22.Shared93 renaming half → minus

open scoped BigOperators

/- Exact cyclic integer coefficients. No prime-place specialization. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.First
open Split.Dyad
open RadialBlock

/-- Integer coefficient array indexed by residues modulo eleven. -/
abbrev Packet :=
  Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.CoeffRow
/-- Translation of an integer packet by a residue. -/
@[expose] def shift (a : F) (p : Packet) : Packet := fun t => p (t - a)

/-- Constancy of all packet coefficients at the value at zero. -/
@[expose] def flat (p : Packet) : Prop := ∀ t : F, p t = p 0

instance (p : Packet) : Decidable (flat p) := by
  unfold flat
  infer_instance

/-- Character evaluation of an integer packet. -/
@[expose] def value (q : ℂ) (p : Packet) : ℂ := ∑ t : F, (p t : ℂ) * chi q t

/-- Pointwise character evaluation of a row of packets. -/
@[expose] def row (q : ℂ) (f : G → Packet) (i : G) : ℂ := value q (f i)

/-- Translation by a natural index with its parity sign. -/
@[expose] def signed (n : ℕ) (p : Packet) : Packet := fun t =>
  (-1 : ℤ)^n * shift (n : F) p t

/-- Fourier output packet obtained by summing signed translates. -/
@[expose] def out (f : G → Packet) (i : G) : Packet := fun t =>
  ∑ j : G, signed (i.val*j.val) (f j) t

variable {q : ℂ}

theorem value_zero (hq : IsPrimitiveRoot q 22) (p : Packet) :
    value q p = 0 ↔ flat p := by
  constructor
  · intro hz t
    have h := Split.Trace.same_fold hq p (fun a : F => a) hz t
    simpa [Split.Trace.fold] using h
  · intro h
    have hsum : (∑ t : F, chi q t) = 0 := by
      simpa [show (1 : F) ≠ 0 by decide] using Split.Trace.orth hq 1
    unfold value
    calc
      _ = ∑ t : F, (p 0 : ℂ) * chi q t := by
        apply Finset.sum_congr rfl
        intro t _
        rw [h t]
      _ = 0 := by rw [← Finset.mul_sum,hsum,mul_zero]

theorem value_shift (hq : IsPrimitiveRoot q 22) (a : F) (p : Packet) :
    value q (shift a p) = chi q a * value q p := by
  unfold value
  rw [Finset.mul_sum]
  let e : F ≃ F :=
    ⟨fun t => t-a, fun t => t+a, fun t => sub_add_cancel t a, fun t => add_sub_cancel_right t a⟩
  apply Fintype.sum_equiv e
  intro t
  change (p (t-a) : ℂ) * chi q t = chi q a * ((p (t-a) : ℂ) * chi q (t-a))
  have add : chi q a * chi q (t-a) = chi q t := by
    rw [← chi_add hq,add_comm a,sub_add_cancel]
  rw [mul_left_comm,add]

theorem phase_nat (hq : IsPrimitiveRoot q 22) (n : ℕ) :
    chi q (n : F) = (q^12)^n := by
  induction n with
  | zero =>
    have z : (0 : F).val = 0 := by decide
    rw [Nat.cast_zero,chi,z]
  | succ n ih =>
    have one : chi q 1 = q^12 := by
      rw [chi,show (1 : F).val = 1 by decide,pow_one]
    rw [Nat.cast_succ,chi_add hq,ih,one,pow_succ (q^12) n]

theorem value_signed (hq : IsPrimitiveRoot q 22) (n : ℕ) (p : Packet) :
    value q (signed n p) = q^n * value q p := by
  have sign : (-1 : ℂ) * q^12 = q := by
    rw [show 12 = 11+1 from rfl,pow_succ,minus hq]
    ring
  calc
    _ = (-1 : ℂ)^n * value q (shift (n : F) p) := by
      unfold value signed
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,mul_assoc]
    _ = _ := by rw [value_shift hq,phase_nat hq,← mul_assoc,← mul_pow,sign]

theorem original_output (hq : IsPrimitiveRoot q 22) (f : G → Packet) (i : G) :
    value q (out f i) = wave q (row q f) i := by
  calc
    _ = ∑ j : G, value q (signed (i.val*j.val) (f j)) := by
      unfold value out
      simp only [Int.cast_sum,Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = _ := by
      unfold wave
      apply Finset.sum_congr rfl
      intro j _
      rw [original_entry]
      exact value_signed hq (i.val*j.val) (f j)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.First
end
