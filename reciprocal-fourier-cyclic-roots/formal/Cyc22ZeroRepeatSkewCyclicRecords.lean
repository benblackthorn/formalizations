module

public import Cyc22DigitsLabelCentralFlatQuadSevenIntegral
public import Cyc22DigitsLabelCentralFlatVector
public import Cyc22ZeroRepeatSkewNativePhase

import Mathlib.Data.Fin.VecNotation

public section

open
  Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold.QuadJets.Seven.Low
    renaming atom → monomial

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold
  renaming CoeffRow → Cyclic11

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.SkewPositive

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
  (phase phase_add phase_zero)
open scoped BigOperators

/-- Pointwise sum of two cyclic coefficient arrays. -/
@[expose] def plus (A B : Cyclic11) : Cyclic11 := fun k => A k+B k
/-- Pointwise difference of two cyclic coefficient arrays. -/
@[expose] def minus (A B : Cyclic11) : Cyclic11 := fun k => A k-B k
/-- Cyclic convolution of coefficients indexed modulo eleven. -/
@[expose] def times (A B : Cyclic11) : Cyclic11 := fun k => ∑ j, A j*B (k-j)
/-- Reflection of the cyclic coefficients by exponent negation. -/
@[expose] def star (A : Cyclic11) : Cyclic11 := fun k => A (-k)
/-- Sum of the two monomials at opposite exponents. -/
@[expose] def E (k : K) : Cyclic11 := plus (monomial k) (monomial (-k))
/-- Three monomials at exponents two, three and negative five. -/
@[expose] def D : Cyclic11 := plus (plus (monomial 2) (monomial 3)) (monomial (-5))
/-- Zero coefficient array on the cyclic group of order eleven. -/
@[expose] def nzero : Cyclic11 := fun _ => 0
/-- Doubled monomial at the specified cyclic exponent. -/
@[expose] def coeffTwo (e : K) : Cyclic11 := plus (monomial e) (monomial e)

/-- Four cyclic coefficient arrays encoding the two signature lists. -/
structure Signature where
  /-- First interior coefficient of the six-term cyclic signature. -/
  M : Cyclic11
  /-- Second interior coefficient of the six-term cyclic signature. -/
  P : Cyclic11
  /-- First interior coefficient of the four-term cyclic signature. -/
  J : Cyclic11
  /-- Last coefficient of the four-term cyclic signature. -/
  Kc : Cyclic11

/-- G,H,J in exactly that order. -/
@[expose] def signature : Fin 3 → Signature
  | 0 => ⟨plus (plus (plus (plus (monomial 0) (monomial 1)) (monomial 2))
      (monomial 3)) (monomial 5),
      plus (plus (plus (plus (plus (plus (plus (monomial 1) (monomial 2))
      (coeffTwo 3)) (monomial 4)) (coeffTwo 5)) (monomial 6)) (monomial 7)) (monomial 8),
      times (monomial (-3)) (plus (monomial 0) (E 1)), monomial 2⟩
  | 1 => ⟨plus (E 1) D, plus (plus (monomial 0) (times (E 1) D)) (star D),
      plus (plus (monomial (-2)) (monomial 4)) (monomial 5), monomial (-4)⟩
  | _ => ⟨plus (E 4) D, plus (plus (monomial 0) (times (E 4) D)) (star D),
      times (monomial 5) (plus (monomial 0) (E 4)), monomial 4⟩

/-- One recurrence step on a triple of cyclic coefficient arrays. -/
@[expose] def groupStep (S : Signature) (r : Fin 3 → Cyclic11) : Fin 3 → Cyclic11 :=
  ![times S.Kc (r 2), minus (r 0) (times (times S.Kc (star S.J)) (r 2)),
    plus (r 1) (times S.J (r 2))]

/-- Iterated power reduction in the three-coordinate cyclic recurrence. -/
@[expose] def groupPower (S : Signature) : ℕ → Fin 3 → Cyclic11
  | 0 => ![monomial 0,nzero,nzero]
  | n+1 => groupStep S (groupPower S n)

/-- Remainder of the literal (P*T+P*)Q_C(T), including zero cubic term. -/
@[expose] def groupRemainder (S : Signature) (d : Fin 3) : Cyclic11 :=
  let r := fun j => groupPower S j d
  minus (plus (plus (plus (plus (times S.P (r 6))
    (times (minus (star S.P) (times S.P S.M)) (r 5)))
    (times (minus (times S.P S.P) (times (star S.P) S.M)) (r 4)))
    (times (minus (times S.P (star S.M)) (times (star S.P) (star S.P))) (r 2)))
    (times (minus (times (star S.P) (star S.M)) S.P) (r 1))) (times (star S.P) (r 0))

/-- G and J minority powers are 0 and 6; H powers are 1 and 5.
The compared coordinates exclude the low B basis power. -/
@[expose] def lowPower (t : Fin 3) : Fin 3 := if t = 1 then 1 else 0
/-- Choice of high exponent five or six from the signature index. -/
@[expose] def highPower (t : Fin 3) : ℕ := if t = 1 then 5 else 6
/-- Comparison coordinate selected by the signature index. -/
@[expose] def comparisonIndex (t : Fin 3) : Fin 3 := if t = 1 then 0 else 1

/-- Cyclic coefficients read from a vector in residue order. -/
@[expose] def coefficients (v : Fin 11 → ℤ) : Cyclic11 := fun k => v ⟨k.val,k.val_lt⟩

/-- Exact printed R0, R1, R2 arrays, not recomputed or searched masks. -/
def recordR (t : Fin 3) : Fin 3 → Cyclic11 :=
  match t with
  | 0 => ![coefficients ![-3,-9,-13,-14,-8,-1,7,12,14,10,5],
      coefficients ![-32,-23,-10,9,24,30,29,17,0,-16,-28],
      coefficients ![2,7,18,16,15,4,-4,-14,-17,-16,-11]]
  | 1 => ![coefficients ![1,2,-1,-1,3,1,-1,1,1,-4,-2],
      coefficients ![0,2,-3,0,1,4,-1,-1,-1,0,-1],
      coefficients ![-2,-1,4,3,-1,-2,1,-2,-3,0,3]]
  | _ => ![coefficients ![-2,-5,1,4,-5,-3,5,2,-4,1,6],
      coefficients ![6,-9,-2,10,-4,-12,3,8,-6,-6,12],
      coefficients ![8,-2,-5,5,2,-7,-3,4,2,-5,1]]

/-- First explicit triple of eleven-entry signed coefficient arrays. -/
def recordSi : Fin 3 → Cyclic11
  | 0 => coefficients ![-1,0,0,-1,-2,-3,-4,-4,-4,-3,-2]
  | 1 => coefficients ![0,0,0,1,1,1,1,0,0,1,1]
  | _ => coefficients ![-3,0,-2,-4,-2,0,-3,-4,-1,-1,-4]

/-- Second explicit triple of eleven-entry signed coefficient arrays. -/
def recordS2 : Fin 3 → Cyclic11
  | 0 => coefficients ![2,2,1,1,0,0,1,1,2,2,3]
  | 1 => coefficients ![1,2,1,1,1,1,1,1,1,0,0]
  | _ => coefficients ![0,2,2,1,1,2,2,0,1,3,1]

/-- The common product on the two sides. -/
def recordProduct : Fin 3 → Cyclic11
  | 0 => coefficients ![-153,-59,55,150,199,184,110,3,-108,-181,-200]
  | 1 => coefficients ![-3,3,0,-5,-1,3,-1,2,7,2,-7]
  | _ => coefficients ![-9,70,-10,-65,30,58,-46,-46,58,28,-68]

/-- A fixed check of the three given arrays, not enumeration of original
positive sites. Both products bind to exactly the archived common array. -/
theorem literal_cross_products (t : Fin 3) (x : K) :
    times (recordR t (comparisonIndex t)) (recordS2 t) x = recordProduct t x ∧
    times (recordR t 2) (recordSi t) x = recordProduct t x := by
  fin_cases t <;> revert x <;> decide +kernel

private def literalJ : Fin 3 → Cyclic11
  | 0 => coefficients ![0,0,0,0,0,0,0,1,1,1,0]
  | 1 => coefficients ![0,0,0,0,1,1,0,0,0,1,0]
  | _ => coefficients ![0,1,0,0,0,1,0,0,0,1,0]

private theorem literalJ_eq (t : Fin 3) :
    (signature t).J = literalJ t := by
  funext i
  fin_cases t <;> revert i <;> decide +kernel

private def literalKJ : Fin 3 → Cyclic11
  | 0 => coefficients ![0,0,0,0,1,1,1,0,0,0,0]
  | 1 => coefficients ![0,0,1,1,0,0,0,0,0,1,0]
  | _ => coefficients ![0,0,0,1,0,0,1,0,0,0,1]

private theorem literalKJ_eq (t : Fin 3) :
    times (signature t).Kc (star (signature t).J) = literalKJ t := by
  rw [literalJ_eq]
  funext i
  fin_cases t <;> revert i <;> decide +kernel

private def literalP : Fin 3 → Cyclic11
  | 0 => coefficients ![0,1,1,2,1,2,1,1,1,0,0]
  | 1 => coefficients ![1,1,1,1,1,2,0,1,1,1,0]
  | _ => coefficients ![1,0,1,0,0,1,1,1,1,2,2]

private theorem literalP_eq (t : Fin 3) :
    (signature t).P = literalP t := by
  funext i
  fin_cases t <;> revert i <;> decide +kernel

private def literalM : Fin 3 → Cyclic11
  | 0 => coefficients ![1,1,1,1,0,1,0,0,0,0,0]
  | 1 => coefficients ![0,1,1,1,0,0,1,0,0,0,1]
  | _ => coefficients ![0,0,1,1,1,0,1,1,0,0,0]

private theorem literalM_eq (t : Fin 3) :
    (signature t).M = literalM t := by
  funext i
  fin_cases t <;> revert i <;> decide +kernel

private def literalPM : Fin 3 → Cyclic11
  | 0 => coefficients ![2,2,3,4,5,6,7,6,7,4,4]
  | 1 => coefficients ![5,3,4,5,6,3,6,5,5,3,5]
  | _ => coefficients ![5,7,7,5,5,5,4,2,3,4,3]

private theorem literalPM_eq (t : Fin 3) :
    times (literalP t) (literalM t) = literalPM t := by
  funext i
  fin_cases t <;> revert i <;> decide +kernel

private def literalPP : Fin 3 → Cyclic11
  | 0 => coefficients ![10,7,7,5,7,7,10,10,13,12,12]
  | 1 => coefficients ![7,10,9,9,7,11,9,9,9,10,10]
  | _ => coefficients ![7,7,6,7,11,11,10,12,12,10,7]

private theorem literalPP_eq (t : Fin 3) :
    times (literalP t) (literalP t) = literalPP t := by
  funext i
  fin_cases t <;> revert i <;> decide +kernel

private def literalStarPM : Fin 3 → Cyclic11
  | 0 => coefficients ![6,3,3,2,3,3,5,5,7,7,6]
  | 1 => coefficients ![3,6,4,4,3,6,4,4,5,6,5]
  | _ => coefficients ![3,3,3,3,6,6,5,6,7,5,3]

private theorem literalStarPM_eq (t : Fin 3) :
    times (star (literalP t)) (literalM t) = literalStarPM t := by
  funext i
  fin_cases t <;> revert i <;> decide +kernel

private def literalPStarM : Fin 3 → Cyclic11
  | 0 => coefficients ![6,6,7,7,5,5,3,3,2,3,3]
  | 1 => coefficients ![3,5,6,5,4,4,6,3,4,4,6]
  | _ => coefficients ![3,3,5,7,6,5,6,6,3,3,3]

private theorem literalPStarM_eq (t : Fin 3) :
    times (literalP t) (star (literalM t)) = literalPStarM t := by
  funext i
  fin_cases t <;> revert i <;> decide +kernel

private def literalStarPStarP : Fin 3 → Cyclic11
  | 0 => coefficients ![10,12,12,13,10,10,7,7,5,7,7]
  | 1 => coefficients ![7,10,10,9,9,9,11,7,9,9,10]
  | _ => coefficients ![7,7,10,12,12,10,11,11,7,6,7]

private theorem literalStarPStarP_eq (t : Fin 3) :
    times (star (literalP t)) (star (literalP t)) = literalStarPStarP t := by
  funext i
  fin_cases t <;> revert i <;> decide +kernel

private def literalStarPStarM : Fin 3 → Cyclic11
  | 0 => coefficients ![2,4,4,7,6,7,6,5,4,3,2]
  | 1 => coefficients ![5,5,3,5,5,6,3,6,5,4,3]
  | _ => coefficients ![5,3,4,3,2,4,5,5,5,7,7]

private theorem literalStarPStarM_eq (t : Fin 3) :
    times (star (literalP t)) (star (literalM t)) = literalStarPStarM t := by
  funext i
  fin_cases t <;> revert i <;> decide +kernel

/-- Storing each consecutive power keeps the kernel checks local to a
single convolution step. Each entry is proved from the preceding one. -/

private def power0 : Fin 3 → Cyclic11 :=
  ![
    monomial 0,
    nzero,
    nzero]

private theorem power0_eq (t : Fin 3) :
    groupPower (signature t) 0 = power0 := by
  rfl

private def power1 : Fin 3 → Cyclic11 :=
  ![
    nzero,
    monomial 0,
    nzero]

private theorem power1_eq (t : Fin 3) :
    groupPower (signature t) 1 = power1 := by
  rw [groupPower,power0_eq]
  rw [groupStep,literalKJ_eq,literalJ_eq]
  funext d x
  fin_cases t <;> fin_cases d <;> revert x <;> decide +kernel

private def power2 : Fin 3 → Cyclic11 :=
  ![
    nzero,
    nzero,
    monomial 0]

private theorem power2_eq (t : Fin 3) :
    groupPower (signature t) 2 = power2 := by
  rw [groupPower,power1_eq]
  rw [groupStep,literalKJ_eq,literalJ_eq]
  funext d x
  fin_cases t <;> fin_cases d <;> revert x <;> decide +kernel

private def power3 : Fin 3 → Fin 3 → Cyclic11
  | 0 => ![
    monomial 2,
    coefficients ![0,0,0,0,-1,-1,-1,0,0,0,0],
    coefficients ![0,0,0,0,0,0,0,1,1,1,0]]
  | 1 => ![
    monomial 7,
    coefficients ![0,0,-1,-1,0,0,0,0,0,-1,0],
    coefficients ![0,0,0,0,1,1,0,0,0,1,0]]
  | _ => ![
    monomial 4,
    coefficients ![0,0,0,-1,0,0,-1,0,0,0,-1],
    coefficients ![0,1,0,0,0,1,0,0,0,1,0]]

private theorem power3_eq (t : Fin 3) :
    groupPower (signature t) 3 = power3 t := by
  rw [groupPower,power2_eq]
  rw [groupStep,literalKJ_eq,literalJ_eq]
  funext d x
  fin_cases t <;> fin_cases d <;> revert x <;> decide +kernel

private def power4 : Fin 3 → Fin 3 → Cyclic11
  | 0 => ![
    coefficients ![1,0,0,0,0,0,0,0,0,1,1],
    coefficients ![-1,-2,-2,-2,-1,0,0,0,0,0,0],
    coefficients ![0,0,0,1,1,2,1,1,0,0,0]]
  | 1 => ![
    coefficients ![1,1,0,0,0,1,0,0,0,0,0],
    coefficients ![-1,-1,-1,-1,0,0,-1,-2,-1,0,0],
    coefficients ![0,0,1,1,0,0,0,1,1,1,1]]
  | _ => ![
    coefficients ![0,0,1,0,0,1,0,0,0,1,0],
    coefficients ![-2,-1,0,0,-2,0,0,-1,-2,0,0],
    coefficients ![0,0,1,1,0,0,1,1,0,0,2]]

private theorem power4_eq (t : Fin 3) :
    groupPower (signature t) 4 = power4 t := by
  rw [groupPower,power3_eq]
  rw [groupStep,literalKJ_eq,literalJ_eq]
  funext d x
  fin_cases t <;> fin_cases d <;> revert x <;> decide +kernel

private def power5 : Fin 3 → Fin 3 → Cyclic11
  | 0 => ![
    coefficients ![0,0,0,0,0,1,1,2,1,1,0],
    coefficients ![-3,-2,-1,0,0,0,0,-1,-2,-3,-3],
    coefficients ![1,2,2,2,1,1,0,0,0,0,1]]
  | 1 => ![
    coefficients ![0,0,0,1,1,1,1,0,0,1,1],
    coefficients ![-2,-2,-1,0,-1,-2,-2,-1,-1,-1,-2],
    coefficients ![1,2,1,1,1,1,1,1,1,0,0]]
  | _ => ![
    coefficients ![1,0,0,2,0,0,1,1,0,0,1],
    coefficients ![0,-2,-3,0,0,-3,-2,0,-1,-3,-1],
    coefficients ![2,1,0,1,2,1,0,1,2,0,0]]

private theorem power5_eq (t : Fin 3) :
    groupPower (signature t) 5 = power5 t := by
  rw [groupPower,power4_eq]
  rw [groupStep,literalKJ_eq,literalJ_eq]
  funext d x
  fin_cases t <;> fin_cases d <;> revert x <;> decide +kernel

private def power6 : Fin 3 → Fin 3 → Cyclic11
  | 0 => ![
    coefficients ![0,1,1,2,2,2,1,1,0,0,0],
    coefficients ![-1,0,0,-1,-2,-3,-4,-4,-4,-3,-2],
    coefficients ![2,2,1,1,0,0,1,1,2,2,3]]
  | 1 => ![
    coefficients ![1,1,1,1,1,0,0,1,2,1,1],
    coefficients ![-2,-1,-2,-3,-3,-2,-2,-2,-2,-2,-3],
    coefficients ![1,1,1,1,1,2,2,1,1,2,2]]
  | _ => ![
    coefficients ![1,2,0,0,2,1,0,1,2,1,0],
    coefficients ![-3,0,-2,-4,-2,0,-3,-4,-1,-1,-4],
    coefficients ![0,2,2,1,1,2,2,0,1,3,1]]

private theorem power6_eq (t : Fin 3) :
    groupPower (signature t) 6 = power6 t := by
  rw [groupPower,power5_eq]
  rw [groupStep,literalKJ_eq,literalJ_eq]
  funext d x
  fin_cases t <;> fin_cases d <;> revert x <;> decide +kernel

/-- Compare the archived R coordinates to the recurrence from the literal
signature. All 3×3×11 checks are finite, and these are exponent coordinates,
not a physical mask census. -/
theorem literal_R_record (t d : Fin 3) (x : K) :
    groupRemainder (signature t) d x = recordR t d x := by
  simp only [groupRemainder,power0_eq,power1_eq,power2_eq,power4_eq,power5_eq,power6_eq,
    literalP_eq,literalM_eq,literalPM_eq,literalPP_eq,literalStarPM_eq,literalPStarM_eq,
    literalStarPStarP_eq,literalStarPStarM_eq]
  fin_cases t <;> fin_cases d <;> revert x <;> decide +kernel

theorem literal_S_record (t : Fin 3) (x : K) :
    groupPower (signature t) (highPower t) (comparisonIndex t) x = recordSi t x ∧
    groupPower (signature t) (highPower t) 2 x = recordS2 t x := by
  have step : groupPower (signature t) (highPower t) =
      if t = 1 then power5 t else power6 t := by
    unfold highPower
    split
    · exact power5_eq t
    · exact power6_eq t
  rw [step]
  fin_cases t <;> revert x <;> decide +kernel

/-- Actual ring identity before specializing any primitive phase. -/
theorem group_cross (t : Fin 3) :
    times (groupRemainder (signature t) (comparisonIndex t))
      (groupPower (signature t) (highPower t) 2) =
    times (groupRemainder (signature t) 2)
      (groupPower (signature t) (highPower t) (comparisonIndex t)) := by
  have hR (j : Fin 3) : groupRemainder (signature t) j = recordR t j :=
    funext (literal_R_record t j)
  have hSi : groupPower (signature t) (highPower t) (comparisonIndex t) = recordSi t :=
    funext fun x => (literal_S_record t x).1
  have hS2 : groupPower (signature t) (highPower t) 2 = recordS2 t :=
    funext fun x => (literal_S_record t x).2
  rw [hR (comparisonIndex t),hR 2,hSi,hS2]
  funext x
  exact (literal_cross_products t x).1.trans (literal_cross_products t x).2.symm

end RF.CyclicRootRoles.At22.SkewPositive
