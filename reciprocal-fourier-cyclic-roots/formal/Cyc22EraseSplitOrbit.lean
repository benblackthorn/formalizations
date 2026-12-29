module

public import Cyc22EraseSplitThree
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

public section

/- A polynomial identity at the same wave survives the remaining
   nonzero exponents. No signal coefficient is Galois-transformed. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Dyad
open scoped BigOperators Classical
open Polynomial

export Legendre.Kary.Signed.C22PrimeNewton (F)
variable {q : ℂ}

/-- Character induced by the twelfth power of the root in the dyad calculation. -/
@[expose] def chi (q : ℂ) (a : F) : ℂ := (q^12)^a.val

theorem chi_add (hq : IsPrimitiveRoot q 22) (a b : F) :
    chi q (a+b) = chi q a * chi q b := by
  have hw := Cyc22.Eleven.Fixture.Transport.Decone.Ledger.Lobe.primitive_wave hq
  have e := congrArg (fun n : ℕ => (q^12)^n) (Nat.mod_add_div (a.val+b.val) 11)
  change (q^12)^((a.val+b.val)%11) = (q^12)^a.val * (q^12)^b.val
  simpa only [pow_add,pow_mul,hw.pow_eq_one,one_pow,mul_one] using e

theorem chi_mul (hq : IsPrimitiveRoot q 22) (a b : F) :
    chi q (a*b) = (chi q a)^b.val := by
  have hw := Cyc22.Eleven.Fixture.Transport.Decone.Ledger.Lobe.primitive_wave hq
  have e := congrArg (fun n : ℕ => (q^12)^n) (Nat.mod_add_div (a.val*b.val) 11)
  change (q^12)^((a.val*b.val)%11) = ((q^12)^a.val)^b.val
  simpa only [pow_add,pow_mul,hw.pow_eq_one,one_pow,mul_one] using e

theorem chi_ne (hq : IsPrimitiveRoot q 22) (a : F) : chi q a ≠ 0 := by
  have z : q ≠ 0 := by
    intro e
    have bad := hq.pow_eq_one
    rw [e,zero_pow (by decide : 22 ≠ 0)] at bad
    exact zero_ne_one bad
  exact pow_ne_zero a.val (pow_ne_zero 12 z)

theorem chi_primitive (hq : IsPrimitiveRoot q 22) {c : F} (hc : c ≠ 0) :
    IsPrimitiveRoot (chi q c) 11 := by
  have hw := Cyc22.Eleven.Fixture.Transport.Decone.Ledger.Lobe.primitive_wave hq
  unfold chi
  constructor
  · rw [← pow_mul,Nat.mul_comm,pow_mul,hw.pow_eq_one,one_pow]
  · intro i hi
    rw [← pow_mul] at hi
    have dv := hw.dvd_of_pow_eq_one _ hi
    have out : ¬ 11 ∣ c.val := by
      intro d
      have nz : c.val ≠ 0 := by
        intro zero
        exact hc (show (c : Fin 11) = (0 : Fin 11) from Fin.ext zero)
      have lt : c.val < 11 := (c : Fin 11).isLt
      exact (Nat.not_le_of_lt lt) (Nat.le_of_dvd (Nat.pos_of_ne_zero nz) d)
    exact ((show Nat.Prime 11 by decide).dvd_mul.mp dv).resolve_left out

theorem lift_zero (hq : IsPrimitiveRoot q 22) {c : F} (hc : c ≠ 0)
    (P : ℤ[X]) (z : aeval (q^12) P = 0) : aeval (chi q c) P = 0 := by
  have hw := Cyc22.Eleven.Fixture.Transport.Decone.Ledger.Lobe.primitive_wave hq
  have hp := chi_primitive hq hc
  have integral : IsIntegral ℤ (q^12) := by
    refine ⟨cyclotomic 11 ℤ,cyclotomic.monic 11 ℤ,?_⟩
    rw [cyclotomic_eq_minpoly hw (by decide)]
    exact minpoly.aeval ℤ (q^12)
  obtain ⟨D,hd⟩ := minpoly.isIntegrallyClosed_dvd integral z
  rw [← cyclotomic_eq_minpoly hw (by decide),cyclotomic_eq_minpoly hp (by decide)] at hd
  rw [hd,map_mul,minpoly.aeval,zero_mul]

/-- Signed layer polynomial at a scaled displacement from the reference key. -/
@[expose] def sheet (W : Finset G) (h a : F) : ℤ[X] :=
  (∑ j ∈ layer W false, X^(a * ((show F from j) - h)).val) -
    ∑ j ∈ layer W true, X^(a * ((show F from j) - h)).val

/-- Evaluation of the signed layer polynomial at the twelfth power of the root. -/
@[expose] def spectrum (q : ℂ) (W : Finset G) (h a : F) := aeval (q^12) (sheet W h a)

theorem scale (hq : IsPrimitiveRoot q 22) (W : Finset G) (h a c : F) :
    aeval (chi q c) (sheet W h a) = spectrum q W h (c*a) := by
  have at_j (j : Key) :
      aeval (chi q c) (X^(a * ((show F from j)-h)).val : ℤ[X]) =
      aeval (q^12) (X^(c * a * ((show F from j)-h)).val : ℤ[X]) := by
    simp only [map_pow,aeval_X,mul_assoc]
    exact (chi_mul hq c (a * ((show F from j)-h))).symm
  unfold spectrum sheet
  simp only [map_sub,map_sum,at_j]

theorem orbit (hq : IsPrimitiveRoot q 22) (W : Finset G) (h a b : F)
    (eqn : spectrum q W h a = spectrum q W h b) (c : F) :
    spectrum q W h (c*a) = spectrum q W h (c*b) := by
  by_cases hc : c = 0
  · simp [hc]
  have z := lift_zero hq hc (sheet W h a - sheet W h b)
    (by rw [map_sub]; exact sub_eq_zero.mpr eqn)
  rw [map_sub,scale hq,scale hq] at z
  exact sub_eq_zero.mp z

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Dyad
end
