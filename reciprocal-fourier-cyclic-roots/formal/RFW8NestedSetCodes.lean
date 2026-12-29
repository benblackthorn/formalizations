module

public import RFW8NestedActualRelativeRead
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

noncomputable section
namespace RF.Central11.W8Nested

open Polynomial
open scoped BigOperators
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

/-- The actual five-key set polynomial; its coefficients never depend
on an arbitrary chosen enumeration. -/
@[expose] def setFiveCode (P : Finset K) : FiveCode :=
  let F := ∏ x ∈ P,(X-C x)
  ⟨-F.coeff 4,F.coeff 3,-F.coeff 2,F.coeff 1,-F.coeff 0⟩

private theorem actual_five_poly (p : Fin 5 → K) :
    (∏ i : Fin 5, (X-C (p i))) =
      (X : K[X])^5-C (actualFive p).e1*X^4+
        C (actualFive p).e2*X^3-C (actualFive p).e3*X^2+
          C (actualFive p).e4*X-C (actualFive p).e5 := by
  simp [actualFive,actualAppend,actualFour,Fin.prod_univ_succ,map_add,map_mul]; ring

theorem set_five_code_read (p : Fin 5 → K) (P : Finset K)
    (inj : Function.Injective p) (read : Finset.univ.image p=P) :
    actualFive p=setFiveCode P := by
  rw [← read]
  unfold setFiveCode
  rw [Finset.prod_image inj.injOn,actual_five_poly]
  cases h : actualFive p with
  | mk e1 e2 e3 e4 e5 =>
    simp

/-- Genuine finite equivalence read, not a choice of label order. -/
theorem enum_image_eq {n : ℕ} (A : Finset K) (e : Fin n ≃ ↥A) :
    Finset.univ.image (fun i => (e i).val)=A := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (e i).property
  · intro hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩

/-- Actual omitted key set is exactly the forced quartic root set.
No assumption that a quartic splits was inserted. -/
theorem forced_roots_actual (c : Fin 4 → K) (h : K)
    (lead : (actualFour c).e3= -h*(1+(actualFour c).e2+(actualFour c).e4)-
      (actualFour c).e1) :
    forcedRoots (actualFour c).e1 (actualFour c).e2 (actualFour c).e4 h =
      Finset.univ.image c := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  ext x
  have e : forcedQuartic (actualFour c).e1 (actualFour c).e2 (actualFour c).e4 h x =
      quarticEval (actualFour c) x := by
    unfold forcedQuartic quarticEval
    rw [lead]
    ring
  rw [forcedRoots,Finset.mem_filter,and_iff_right (Finset.mem_univ x),e,quartic_eval_product,
    Finset.prod_eq_zero_iff,Finset.mem_image]
  constructor
  · rintro ⟨i,_,hi⟩
    exact ⟨i,Finset.mem_univ _,(sub_eq_zero.mp hi).symm⟩
  · rintro ⟨i,_,hi⟩
    exact ⟨i,Finset.mem_univ _,sub_eq_zero.mpr hi.symm⟩

/-- The exact twelve old centered row shapes paired with their elementary
quintic coefficient code. No determinant or physical mask is tested. -/
@[expose] def nestedRowTag (i : Fin 12) : Finset K :=
  match i.val with
  | 0 => {0,2,3,8,9}
  | 1 => {0,2,4,7,9}
  | 2 => {0,2,5,6,9}
  | 3 => {0,3,4,7,8}
  | 4 => {0,3,5,6,8}
  | 5 => {0,4,5,6,7}
  | 6 => {0,2,5,7,8}
  | 7 => {0,3,4,6,9}
  | 8 => {2,3,4,5,8}
  | 9 => {3,6,7,8,9}
  | 10 => {2,3,4,6,7}
  | _ => {4,5,7,8,9}

/-- Quintic coefficients associated to the designated row configuration. -/
@[expose] def nestedRowCode (i : Fin 12) : FiveCode :=
  match i.val with
  | 0 => ⟨0,9,0,3,0⟩
  | 1 => ⟨0,2,0,9,0⟩
  | 2 => ⟨0,4,0,1,0⟩
  | 3 => ⟨0,8,0,1,0⟩
  | 4 => ⟨0,10,0,5,0⟩
  | 5 => ⟨0,3,0,4,0⟩
  | 6 => ⟨0,6,3,10,0⟩
  | 7 => ⟨0,6,8,10,0⟩
  | 8 => ⟨0,7,7,10,3⟩
  | 9 => ⟨0,7,4,10,8⟩
  | 10 => ⟨0,9,3,7,7⟩
  | _ => ⟨0,9,8,7,4⟩

theorem nested_row_tag_image :
    Finset.univ.image nestedRowTag = nestedNormalizedRowsLiteral := by decide

theorem nested_row_code_read (i : Fin 12) :
    setFiveCode (nestedRowTag i)=nestedRowCode i := by
  let p : Fin 12 → Fin 5 → K := fun j =>
    match j.val with
    | 0 => ![0,2,3,8,9]
    | 1 => ![0,2,4,7,9]
    | 2 => ![0,2,5,6,9]
    | 3 => ![0,3,4,7,8]
    | 4 => ![0,3,5,6,8]
    | 5 => ![0,4,5,6,7]
    | 6 => ![0,2,5,7,8]
    | 7 => ![0,3,4,6,9]
    | 8 => ![2,3,4,5,8]
    | 9 => ![3,6,7,8,9]
    | 10 => ![2,3,4,6,7]
    | _ => ![4,5,7,8,9]
  have eq_iff (A B : FiveCode) : A = B ↔
      A.e1 = B.e1 ∧ A.e2 = B.e2 ∧ A.e3 = B.e3 ∧ A.e4 = B.e4 ∧ A.e5 = B.e5 := by
    cases A
    cases B
    simp
  have checks : ∀ j, Function.Injective (p j) ∧
      Finset.univ.image (p j) = nestedRowTag j ∧ actualFive (p j) = nestedRowCode j := by
    simp only [eq_iff]
    decide +kernel
  obtain ⟨inj,read,code⟩ := checks i
  exact (set_five_code_read (p i) _ inj read).symm.trans code

end RF.Central11.W8Nested
end
