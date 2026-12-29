module

import Cyc22ActualPureFourierRelationAntipodalSupport
import Cyc22DigitsLabel
import Cyc22Shared93Phase
public import Cyc22ActualCentralResidualCorank
public import Cyc22ActualPositiveTransformCRT
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

/-- Additive character obtained from the twelfth power of the projective root. -/
@[expose] def phase (q : C22ProjectiveRoot) (u : K) : ℂ :=
  (q.val ^ 12) ^ u.val

/-- Parity coordinate of a site modulo twenty-two. -/
@[expose] def parity (i : Fin 22) : Fin 2 := c22ActualSiteParity i

/-- Residue coordinate of a site modulo eleven. -/
@[expose] def residue (i : Fin 22) : K := c22ActualSiteResidue i

/-- Fourier sign from the product of two parity coordinates. -/
@[expose] def sign (a b : Fin 2) : ℂ := (-1 : ℂ) ^ (a.val * b.val)

open Cyc22.Shared93 renaming cut_pow → reduce_power

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
  renaming c22_primitive_pow_eleven_eq_neg_one → half_turn

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Digits renaming root11 → primitive

theorem phase_zero (q : C22ProjectiveRoot) : phase q 0 = 1 := by
  simp [phase]

theorem phase_add (q : C22ProjectiveRoot) (x y : K) :
    phase q (x + y) = phase q x * phase q y := by
  unfold phase
  rw [ZMod.val_add, reduce_power (primitive q).pow_eq_one, pow_add]

theorem phase_inj (q : C22ProjectiveRoot) : Function.Injective (phase q) := by
  intro x y h
  exact ZMod.val_injective 11 ((primitive q).pow_inj x.val_lt y.val_lt h)

theorem phase_ne (q : C22ProjectiveRoot) (x : K) : phase q x ≠ 0 := by
  intro h
  have e := phase_add q x (-x)
  rw [add_neg_cancel, phase_zero, h, zero_mul] at e
  exact one_ne_zero e

theorem sign_ne (a b : Fin 2) : sign a b ≠ 0 := by
  exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

theorem pow_mul_reduced {z : ℂ} {n : ℕ} (h : z ^ n = 1) (a b : ℕ) :
    z ^ (a * b) = z ^ (a % n * (b % n)) := by
  rw [← reduce_power h (a * b), Nat.mul_mod a b n]
  exact reduce_power h _

theorem entry (q : C22ProjectiveRoot) (U V : Finset (Fin 22)) (i : ↥U) (j : ↥V) :
    c22OrderedFourierMinor q U V i j =
      sign (parity i.val) (parity j.val) * phase q (residue i.val * residue j.val) := by
  rw [c22OrderedFourierMinor_entry]
  let n := i.val.val * j.val.val
  have h₂ : sign (parity i.val) (parity j.val) = (-1 : ℂ)^n := by
    change (-1 : ℂ) ^ ((i.val.val % 2) * (j.val.val % 2)) = _
    have h : (-1 : ℂ)^2 = 1 := by norm_num
    exact (pow_mul_reduced h i.val.val j.val.val).symm
  have h₁₁ : phase q (residue i.val * residue j.val) = (q.val ^ 12) ^ n := by
    change (q.val ^ 12) ^ (((i.val.val : K) * (j.val.val : K)).val) = _
    rw [← Nat.cast_mul, ZMod.val_natCast]
    exact reduce_power (primitive q).pow_eq_one n
  rw [h₂, h₁₁, ← half_turn q, ← pow_mul, ← pow_mul, ← pow_add]
  change q.val ^ n = _
  rw [show 11 * n + 12 * n = n + 22 * n by ring, pow_add, pow_mul q.val 22 n,
    q.property.pow_eq_one, one_pow, mul_one]

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
