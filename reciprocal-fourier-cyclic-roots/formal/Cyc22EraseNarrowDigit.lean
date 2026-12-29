module

public import Cyc22EraseNarrowMap
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

public section

/- One integer specialization with no primality or unit assumptions. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Narrow
open scoped BigOperators Classical
open Polynomial Split.Dyad

/-- Encoding base equal to two to the power 512. -/
@[expose] def base : ℕ := (2^256)^2
/-- Sum of the first ten positive powers of the encoding base. -/
@[expose] def tail : ℕ := ∑ t ∈ Finset.range 10, base^(t+1)
attribute [local irreducible] tail

/-- Residue ring modulo one plus the sum of the ten positive base powers. -/
abbrev Digit := ZMod (Nat.succ tail)
/-- Class of the encoding base in the digit ring. -/
@[expose] def point : Digit := (base : Digit)

theorem root : aeval point (cyclotomic 11 ℤ) = 0 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  rw [cyclotomic_prime ℤ 11,map_sum]
  simp only [map_pow,aeval_X]
  decide +kernel

theorem forward {q : ℂ} (hq : IsPrimitiveRoot q 22) (P : ℤ[X])
    (z : aeval (q^12) P = 0) : aeval point P = 0 := by
  have hw : IsPrimitiveRoot (q^12) 11 := by
    have hs := chi_primitive hq (c := 1) (by decide)
    rw [chi,show (1 : F).val = 1 by decide,pow_one] at hs
    exact hs
  have integral : IsIntegral ℤ (q^12) := by
    refine ⟨cyclotomic 11 ℤ,cyclotomic.monic 11 ℤ,?_⟩
    rw [cyclotomic_eq_minpoly hw (by decide)]
    exact minpoly.aeval ℤ (q^12)
  obtain ⟨d,hd⟩ := minpoly.isIntegrallyClosed_dvd integral z
  rw [← cyclotomic_eq_minpoly hw (by decide)] at hd
  rw [hd,map_mul,root,zero_mul]

/-- Evaluation of an integer packet at the encoded base. -/
@[expose] def digit (p : Packet) : Digit := ∑ t : Axis, (p t : Digit) * point^t.val

/-- Narrow test data encoded by the packet digits and reduced Fourier powers. -/
@[expose] def code (i : Index) : Data Digit :=
  ⟨fun k j => (-point)^((k.val*j.val)%22),
    fun k => digit (left i k),fun j => digit (right i j)⟩

theorem at_digit (i : Index) :
    aeval point ((encoded i).test i) = (code i).test i := by
  apply Data.natural i (aeval point : ℤ[X] →ₐ[ℤ] Digit).toRingHom (encoded i) (code i)
  · intro k j
    change aeval point ((-X : ℤ[X])^(k.val*j.val)) = (-point)^((k.val*j.val)%22)
    rw [map_pow,map_neg,aeval_X]
    let n := k.val*j.val
    change (-point)^n = (-point)^(n%22)
    calc
      _ = (-point)^((n%22)+22*(n/22)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,show (-point)^22 = 1 by decide +kernel,one_pow,mul_one]
  · intro k
    exact evaluate point (left i k)
  · intro j
    exact evaluate point (right i j)

/-- Nonvanishing of the digit test for the selected narrow configuration. -/
@[expose] def Paid (i : Index) : Prop := (code i).test i ≠ 0

instance (i : Index) : Decidable (Paid i) := by unfold Paid; infer_instance

theorem certify (i : Index) (marks : ∀ k, At i k) (ok : Paid i)
    (q : ℂ) (hq : IsPrimitiveRoot q 22) : Radial q (A i) (V i) := by
  apply of_nonzero i q hq marks
  intro zero
  apply ok
  rw [← at_digit i]
  apply forward hq
  rw [at_complex i q hq,zero]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Narrow
end
