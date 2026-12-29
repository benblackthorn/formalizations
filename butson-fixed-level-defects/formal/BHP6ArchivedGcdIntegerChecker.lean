module

public import BHP6ArchivedMinorCoefficients
public import BHP6MonicGcdCertificateSoundness
import Mathlib.Algebra.Polynomial.CoeffList

public section

namespace BHP6.ArchivedGcd

open Polynomial
open scoped BigOperators Polynomial
open BHP6.MarkedTraceInput

/-- Gcd coefficients in ascending order. The polynomials A and B have
integer coefficients. Multiplication by D clears denominators in the
Bézout coefficients U and V. -/
@[expose] def gVec : List ℤ :=
  [1, 0, 13, 0, 78,
   0, 286, 0, 715, 0,
   1287, 0, 1716, 0, 1716,
   0, 1287, 0, 715, 0,
   286, 0, 78, 0, 13,
   0, 1]

/-- Ascending coefficients of the first minor after division by `(1+t²)^13`. -/
@[expose] def aVec : List ℤ :=
  [-32, -80, 208, 512, 64,
   -560, -400, -32, -32, 336,
   176, -448, 0, 304, 16,
   -32]

/-- Ascending coefficients of the second minor after division by `(1+t²)^13`. -/
@[expose] def bVec : List ℤ :=
  [0, -32, -4, -752, 4,
   -3408, 1612, -4000, 4020, -1728,
   -8780, -1584, 5452, -1232, 260,
   -64, -4]

/-- Integer coefficients multiplying the first quotient in the cleared Bézout identity. -/
@[expose] def uVec : List ℤ :=
  [-41380164403200, 74850602178392, -420855466755293, 371571481164195, -1559864590268414,
   1051419443518702, -1807919914786079, 1291630770734749, -8103988581364, -2863804429377988,
   -1070714587970587, 2102652460694141, -473756369992718, 100056190500990, -23061096242665,
   -1461642083261]

/-- Integer coefficients multiplying the second quotient in the cleared Bézout identity. -/
@[expose] def vVec : List ℤ :=
  [28599808829608, -38817083415188, -162229902636504, -53720166313424, 172009230014568,
   146429521572412, -1714443754792, 29725988143200, -92022341387272, -99218333530492,
   152200023323928, 23940297747824, -108557063224584, -8447985049132, 11693136666088]

/-- Nonzero constant on the right of the integral Bézout identity. -/
@[expose] def scale : ℤ := 1324165260902400

/-- Coefficient of degree `n` in the product of two ascending coefficient lists. -/
@[expose] def conv (a b : List ℤ) (n : ℕ) : ℤ :=
  ∑ ij ∈ Finset.antidiagonal n, a.getD ij.1 0 * b.getD ij.2 0

private theorem p_check (i : Fin 43) :
    conv gVec aVec i.val = (archivedCoefficients .first).getD i.val 0 := by
  revert i
  decide

private theorem q_check (i : Fin 43) :
    conv gVec bVec i.val = (archivedCoefficients .second).getD i.val 0 := by
  revert i
  decide

private theorem bez_check (i : Fin 43) :
    conv uVec aVec i.val + conv vVec bVec i.val = [scale].getD i.val 0 := by
  revert i
  decide

private theorem getD_zero {a : List ℤ} {n : ℕ} (h : a.length ≤ n) :
    a.getD n 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

private theorem conv_tail {a b : List ℤ} {n : ℕ}
    (h : a.length + b.length ≤ n+1) : conv a b n = 0 := by
  unfold conv
  apply Finset.sum_eq_zero
  intro ij hij
  have hsum := Finset.mem_antidiagonal.mp hij
  by_cases hi : a.length ≤ ij.1
  · rw [getD_zero hi, zero_mul]
  · have hj : b.length ≤ ij.2 := by omega
    rw [getD_zero hj, mul_zero]

private theorem coeff_product (a b : List ℤ) (n : ℕ) :
    (ofCoeffList a * ofCoeffList b).coeff n = conv a b n := by
  simp [conv, Polynomial.coeff_mul]

private theorem integer_factor (a b c : List ℤ)
    (ab : a.length+b.length ≤ 44) (len : c.length ≤ 43)
    (h : ∀ i : Fin 43, conv a b i.val = c.getD i.val 0) :
    ofCoeffList c = ofCoeffList a * ofCoeffList b := by
  ext n
  rw [Polynomial.coeff_ofCoeffList, coeff_product]
  by_cases hn : n < 43
  · exact (h ⟨n,hn⟩).symm
  · rw [getD_zero (by omega : c.length ≤ n), conv_tail (by omega : a.length+b.length ≤ n+1)]

private theorem integer_bez :
    ofCoeffList uVec * ofCoeffList aVec + ofCoeffList vVec * ofCoeffList bVec = C scale := by
  have hc : ofCoeffList [scale] = C scale := by simp [Polynomial.ofCoeffList_cons]
  rw [← hc]
  ext n
  rw [Polynomial.coeff_add, coeff_product, coeff_product, Polynomial.coeff_ofCoeffList]
  by_cases hn : n < 43
  · exact bez_check ⟨n,hn⟩
  · have h₁ : uVec.length+aVec.length ≤ 44 := by decide
    have h₂ : vVec.length+bVec.length ≤ 44 := by decide
    rw [conv_tail (by omega : uVec.length+aVec.length ≤ n+1),
      conv_tail (by omega : vVec.length+bVec.length ≤ n+1)]
    rw [getD_zero (by simp; omega : ([scale] : List ℤ).length ≤ n), add_zero]

/-- Rational polynomial obtained by extending an integer coefficient list. -/
noncomputable def liftVec (a : List ℤ) : ℚ[X] :=
  (ofCoeffList a).map (Int.castRingHom ℚ)

private theorem lift_coeff (a : List ℤ) (n : ℕ) :
    (liftVec a).coeff n = (a.getD n 0 : ℚ) := by
  simp [liftVec, Polynomial.coeff_map]

private theorem archived_lift (m : Mark) :
    archivedPolynomial m = liftVec (archivedCoefficients m) := by
  classical
  ext n
  rw [lift_coeff]
  by_cases hn : n < 43
  · let j : Fin 43 := ⟨n,hn⟩
    unfold archivedPolynomial
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
    · simp [j]
    · intro i _ hij
      have hv : i.val ≠ n := fun e => hij (Fin.ext e)
      simp [Polynomial.coeff_monomial, Ne.symm hv]
    · simp
  · have len : (archivedCoefficients m).length ≤ 43 := by
      cases m <;> decide
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      (by have h := archived_degree_bound m; omega)]
    rw [getD_zero (by omega : (archivedCoefficients m).length ≤ n), Int.cast_zero]

private theorem g_decoded : liftVec gVec = (X^2+1)^13 := by
  rw [liftVec, Polynomial.map_ofCoeffList]
  norm_num [gVec, Polynomial.ofCoeffList_cons, map_ofNat]
  ring

theorem archived_gcd :
    gcd (archivedPolynomial .first) (archivedPolynomial .second) = (X^2+1)^13 := by
  have hpZ := integer_factor gVec aVec (archivedCoefficients .first)
    (by decide) (by decide) (fun i => p_check i)
  have hqZ := integer_factor gVec bVec (archivedCoefficients .second)
    (by decide) (by decide) (fun i => q_check i)
  have hp : archivedPolynomial .first = liftVec gVec * liftVec aVec := by
    rw [archived_lift, liftVec, hpZ, Polynomial.map_mul]
    rfl
  have hq : archivedPolynomial .second = liftVec gVec * liftVec bVec := by
    rw [archived_lift, liftVec, hqZ, Polynomial.map_mul]
    rfl
  have hz : liftVec uVec * liftVec aVec + liftVec vVec * liftVec bVec = C (scale : ℚ) := by
    simpa only [liftVec, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      Int.coe_castRingHom] using
      congrArg (Polynomial.map (Int.castRingHom ℚ)) integer_bez
  have hm : (liftVec gVec).Monic := by
    rw [g_decoded]
    exact ((monic_X.pow 2).add_of_left (by simp)).pow 13
  exact (BHP6.PolynomialCertificate.monic_gcd_of_scaled_quotient_bezout
    (show (scale : ℚ) ≠ 0 by norm_num [scale]) hm hp hq hz).trans g_decoded

end BHP6.ArchivedGcd
