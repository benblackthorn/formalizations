module

import Cyc22ActualPureFourierRelationAntipodalSupport
public import Cyc22OrbitAffineSites
public import Cyc22ActualPositiveTransformCore
public import Cyc22PrimeSupport
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public import Mathlib.Data.Nat.ModEq

public section

/-! Exact original C22 site j ↔ (j mod 2, j mod 11), with inverse 11s+12r modulo 22. The
positive entry at the supplied primitive q is the product of the physical parity sign and the
prime phase at q^12. This is not the half-index parametrization of a single parity at q². The
positive transform on that q splits into the sum and difference of the two literal input slices,
at the very same output sites. No support cardinality, field descent, or rigidity premise is
asserted. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.C22PrimeNewton (fourierEval)

/-- Parity of the integer representative of a physical site. -/
@[expose] def c22ActualSiteParity (a : Fin 22) : Fin 2 :=
  ⟨a.val % 2, Nat.mod_lt _ (by decide)⟩

/-- Physical site reduced modulo eleven. -/
@[expose] def c22ActualSiteResidue :=
  @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.c22OrbitResidue

theorem c22ActualSiteResidue_val (a : Fin 22) : (c22ActualSiteResidue a).val = a.val % 11 :=
  ZMod.val_natCast 11 a.val

/-- Physical site reconstructed by the CRT coefficients eleven and twelve. -/
def c22ActualSiteAtCRT (s : Fin 2) (r : ZMod 11) : Fin 22 :=
  ⟨(11 * s.val + 12 * r.val) % 22, Nat.mod_lt _ (by decide)⟩

private theorem c22_crt_encode_mod_two (s r : ℕ) :
    11 * s + 12 * r ≡ s [MOD 2] := by
  have hs : 11 ≡ 1 [MOD 2] := by decide
  have hr : 12 ≡ 0 [MOD 2] := by decide
  simpa only [one_mul, zero_mul, add_zero] using (hs.mul_right s).add (hr.mul_right r)

private theorem c22_crt_encode_mod_eleven (s r : ℕ) :
    11 * s + 12 * r ≡ r [MOD 11] := by
  have hs : 11 ≡ 0 [MOD 11] := by decide
  have hr : 12 ≡ 1 [MOD 11] := by decide
  simpa only [zero_mul, one_mul, zero_add] using (hs.mul_right s).add (hr.mul_right r)

theorem c22_crt_recombine_mod (n s r : ℕ)
    (hTwo : n ≡ s [MOD 2]) (hEleven : n ≡ r [MOD 11]) :
    n ≡ 11 * s + 12 * r [MOD 22] :=
  (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 11)).mp
    ⟨hTwo.trans (c22_crt_encode_mod_two s r).symm,
      hEleven.trans (c22_crt_encode_mod_eleven s r).symm⟩

theorem c22ActualSiteAtCRT_parity (s : Fin 2) (r : ZMod 11) :
    c22ActualSiteParity (c22ActualSiteAtCRT s r) = s := by
  have h := (Nat.ModEq.of_dvd (by decide : (2 : ℕ) ∣ 22)
    (Nat.mod_modEq (11 * s.val + 12 * r.val) 22)).trans
    (c22_crt_encode_mod_two s.val r.val)
  apply Fin.ext
  change ((11 * s.val + 12 * r.val) % 22) % 2 = s.val
  change ((11 * s.val + 12 * r.val) % 22) % 2 = s.val % 2 at h
  exact h.trans (Nat.mod_eq_of_lt s.isLt)

theorem c22ActualSiteAtCRT_residue (s : Fin 2) (r : ZMod 11) :
    c22ActualSiteResidue (c22ActualSiteAtCRT s r) = r := by
  have h := (Nat.ModEq.of_dvd (by decide : (11 : ℕ) ∣ 22)
    (Nat.mod_modEq (11 * s.val + 12 * r.val) 22)).trans
    (c22_crt_encode_mod_eleven s.val r.val)
  change (((11 * s.val + 12 * r.val) % 22 : ℕ) : ZMod 11) = r
  calc
    _ = (r.val : ZMod 11) := (ZMod.natCast_eq_natCast_iff _ _ 11).mpr h
    _ = _ := ZMod.natCast_zmod_val r

/-- Equivalence between physical sites and parity-residue pairs. -/
@[expose] def c22ActualSiteCRTEquiv : Fin 22 ≃ Fin 2 × ZMod 11 where
  toFun a := (c22ActualSiteParity a, c22ActualSiteResidue a)
  invFun p := c22ActualSiteAtCRT p.1 p.2
  left_inv a := by
    have h := c22_crt_recombine_mod a.val (a.val % 2) (a.val % 11)
      (Nat.mod_modEq a.val 2).symm (Nat.mod_modEq a.val 11).symm
    apply Fin.ext
    change (11 * (a.val % 2) + 12 * (c22ActualSiteResidue a).val) % 22 = a.val
    rw [c22ActualSiteResidue_val]
    change a.val % 22 = (11 * (a.val % 2) + 12 * (a.val % 11)) % 22 at h
    exact h.symm.trans (Nat.mod_eq_of_lt a.isLt)
  right_inv := by
    rintro ⟨s, r⟩
    exact Prod.ext (c22ActualSiteAtCRT_parity s r) (c22ActualSiteAtCRT_residue s r)

/-- Prime root obtained by raising the primitive twenty-second root to power twelve. -/
def c22ActualCRTPrimeRoot (q : C22ProjectiveRoot) : ℂ := q.val ^ (12 : ℕ)

theorem c22ActualCRTPrimeRoot_isPrimitiveRoot (q : C22ProjectiveRoot) :
    IsPrimitiveRoot (c22ActualCRTPrimeRoot q) 11 := by
  have hTwo : IsPrimitiveRoot (q.val ^ (2 : ℕ)) 11 :=
    q.property.pow_of_dvd (p := 2) (by decide) (by decide)
  simpa only [c22ActualCRTPrimeRoot, ← pow_mul q.val 2 6] using
    hTwo.pow_of_coprime 6 (by decide : Nat.Coprime 6 11)

/-- Literal positive entry at original selected sites; no relabeling
of the exponent within a parity is used. -/
theorem c22ActualPositiveEntry_crt (q : C22ProjectiveRoot) (j a : Fin 22) :
    q.val ^ (j.val * a.val) =
      (-1 : ℂ) ^ ((c22ActualSiteParity j).val * (c22ActualSiteParity a).val) *
        c22ActualCRTPrimeRoot q ^ ((c22ActualSiteResidue j).val *
          (c22ActualSiteResidue a).val) := by
  let U := (j.val % 2) * (a.val % 2)
  let V := (j.val % 11) * (a.val % 11)
  have hCong : j.val * a.val ≡ 11 * U + 12 * V [MOD 22] :=
    c22_crt_recombine_mod _ _ _
      ((Nat.mod_modEq j.val 2).symm.mul (Nat.mod_modEq a.val 2).symm)
      ((Nat.mod_modEq j.val 11).symm.mul (Nat.mod_modEq a.val 11).symm)
  change (j.val * a.val) % 22 = (11 * U + 12 * V) % 22 at hCong
  have hPow : q.val ^ (j.val * a.val) = q.val ^ (11 * U + 12 * V) := by
    calc
      _ = q.val ^ ((j.val * a.val) % 22) := by
        simpa only [q.property.eq_orderOf] using (pow_mod_orderOf q.val (j.val * a.val)).symm
      _ = q.val ^ ((11 * U + 12 * V) % 22) := congrArg (fun n : ℕ => q.val ^ n) hCong
      _ = _ := by
        simpa only [q.property.eq_orderOf] using pow_mod_orderOf q.val (11 * U + 12 * V)
  rw [c22ActualSiteResidue_val j, c22ActualSiteResidue_val a]
  change q.val ^ (j.val * a.val) = (-1 : ℂ) ^ U * (q.val ^ (12 : ℕ)) ^ V
  rw [hPow, pow_add, pow_mul q.val 11 U, pow_mul q.val 12 V,
    c22_primitive_pow_eleven_eq_neg_one]

/-- Restriction of a physical word to one parity in CRT coordinates. -/
@[expose] def c22ActualCRTParityWord (w : Fin 22 → ℂ) (s : Fin 2) : ZMod 11 → ℂ :=
  fun x => w (c22ActualSiteAtCRT s x)

/-- On the actual output site of physical parity t, the two original
input parity slices contribute with relative sign (-1)^t. -/
theorem c22ActualPositiveTransform_crtParity (q : C22ProjectiveRoot) (w : Fin 22 → ℂ)
    (t : Fin 2) (r : ZMod 11) :
    c22ActualPositiveTransform q w (c22ActualSiteAtCRT t r) =
      fourierEval (c22ActualCRTPrimeRoot q) (c22ActualCRTParityWord w 0) r +
        (-1 : ℂ) ^ t.val *
          fourierEval (c22ActualCRTPrimeRoot q) (c22ActualCRTParityWord w 1) r := by
  let a := c22ActualSiteAtCRT t r
  let f (j : Fin 22) := w j * q.val ^ (j.val * a.val)
  let g (s : Fin 2) := (-1 : ℂ) ^ (s.val * t.val) *
    fourierEval (c22ActualCRTPrimeRoot q) (c22ActualCRTParityWord w s) r
  change (∑ j : Fin 22, f j) = _
  calc
    _ = ∑ p : Fin 2 × ZMod 11, f (c22ActualSiteCRTEquiv.symm p) :=
      (Equiv.sum_comp c22ActualSiteCRTEquiv.symm f).symm
    _ = ∑ s : Fin 2, ∑ x : ZMod 11, f (c22ActualSiteAtCRT s x) := by
      rw [Fintype.sum_prod_type]; rfl
    _ = ∑ s : Fin 2, g s := by
      refine Finset.sum_congr rfl ?_
      intro s _
      dsimp only [g]
      unfold fourierEval
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro x _
      change w (c22ActualSiteAtCRT s x) *
          q.val ^ ((c22ActualSiteAtCRT s x).val * (c22ActualSiteAtCRT t r).val) =
        (-1 : ℂ) ^ (s.val * t.val) *
          (w (c22ActualSiteAtCRT s x) * (c22ActualCRTPrimeRoot q) ^ (r.val * x.val))
      have hEntry := c22ActualPositiveEntry_crt q (c22ActualSiteAtCRT s x) (c22ActualSiteAtCRT t r)
      simp only [c22ActualSiteAtCRT_parity, c22ActualSiteAtCRT_residue] at hEntry
      rw [hEntry, Nat.mul_comm x.val r.val]
      exact mul_left_comm _ _ _
    _ = g 0 + g 1 := Fin.sum_univ_two g
    _ = _ := by
      have hZero : (0 : Fin 2).val = 0 := rfl
      have hOne : (1 : Fin 2).val = 1 := rfl
      simp only [g, hZero, hOne, zero_mul, pow_zero, one_mul]

/-- The exact two prime channels of the positive-sign convention. -/
theorem c22ActualPositiveTransform_crt_channels (q : C22ProjectiveRoot) (w : Fin 22 → ℂ)
    (r : ZMod 11) :
    c22ActualPositiveTransform q w (c22ActualSiteAtCRT 0 r) =
      fourierEval (c22ActualCRTPrimeRoot q)
        (fun x => c22ActualCRTParityWord w 0 x + c22ActualCRTParityWord w 1 x) r ∧
    c22ActualPositiveTransform q w (c22ActualSiteAtCRT 1 r) =
      fourierEval (c22ActualCRTPrimeRoot q)
        (fun x => c22ActualCRTParityWord w 0 x - c22ActualCRTParityWord w 1 x) r := by
  have hZero : (0 : Fin 2).val = 0 := rfl
  have hOne : (1 : Fin 2).val = 1 := rfl
  constructor
  · simp only [c22ActualPositiveTransform_crtParity, hZero, pow_zero, one_mul,
      fourierEval, add_mul, Finset.sum_add_distrib]
  · simp only [c22ActualPositiveTransform_crtParity, hOne, pow_one, fourierEval,
      sub_eq_add_neg, add_mul, neg_mul, one_mul,
      Finset.sum_add_distrib, Finset.sum_neg_distrib]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end

end
