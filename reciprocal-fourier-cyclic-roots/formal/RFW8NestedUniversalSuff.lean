module

public import RFW8NestedFixedSuff
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Fin.VecNotation

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

noncomputable section
namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat

open RF.Central11.CoefficientSaturation (character character_add)
open scoped BigOperators

/-- Zero and two opposite pairs of row labels. -/
@[expose] def w8SymmetricRows (r s : K) : Fin 5 → K := ![0,r,-r,s,-s]
/-- Two opposite pairs of column labels. -/
@[expose] def w8SymmetricCols (r s : K) : Fin 4 → K := ![r,-r,s,-s]

private def w8RowNegOrder : Equiv.Perm (Fin 5) :=
  Equiv.swap (1 : Fin 5) 2 * Equiv.swap 3 4

private def w8ColNegOrder : Equiv.Perm (Fin 5) :=
  Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 3

private theorem w8_symmetric_minor_even (w : ℂ) (r s t u v : K) :
    w8NestedMinor w (w8SymmetricRows r s) (w8SymmetricCols t u) v =
      w8NestedMinor w (w8SymmetricRows r s) (w8SymmetricCols t u) (-v) := by
  simp only [w8_nested_minor_literal]
  let z := w8SymmetricRows r s
  let a := w8SymmetricCols t u
  let M : Matrix (Fin 5) (Fin 5) ℂ := fun i j =>
    character w 1 (z i*Fin.lastCases (-v) a j)
  have zr (i : Fin 5) : z (w8RowNegOrder i)= -z i := by
    fin_cases i <;> simp [z,w8SymmetricRows,w8RowNegOrder,
      Equiv.Perm.mul_apply,Equiv.swap_apply_def]
  have ar (j : Fin 5) : (Fin.lastCases (-v) a (w8ColNegOrder j) : K)=
      -(Fin.lastCases v a j : K) := by
    have tuple (b : K) (k : Fin 5) : (Fin.lastCases b a k : K) = ![t,-t,u,-u,b] k := by
      fin_cases k <;> rfl
    rw [tuple,tuple]
    fin_cases j <;> simp [w8ColNegOrder,Equiv.Perm.mul_apply,Equiv.swap_apply_def]
  have e : (fun i j : Fin 5 => character w 1 (z i*Fin.lastCases v a j)) =
      (M.submatrix id w8ColNegOrder).submatrix w8RowNegOrder id := by
    ext i j
    change _ = character w 1 (z (w8RowNegOrder i)*
      Fin.lastCases (-v) a (w8ColNegOrder j))
    rw [zr,ar,neg_mul_neg]
  rw [e,Matrix.det_permute,Matrix.det_permute']
  have rs : (Equiv.Perm.sign w8RowNegOrder : ℤ)=1 := by
    simp [w8RowNegOrder,Equiv.Perm.sign_mul,
      show (1 : Fin 5)≠2 by decide,show (3 : Fin 5)≠4 by decide]
  have cs : (Equiv.Perm.sign w8ColNegOrder : ℤ)=1 := by
    simp [w8ColNegOrder,Equiv.Perm.sign_mul,
      show (0 : Fin 5)≠1 by decide,show (2 : Fin 5)≠3 by decide]
  change ((Equiv.Perm.sign w8RowNegOrder : ℤ) : ℂ)*
    (((Equiv.Perm.sign w8ColNegOrder : ℤ) : ℂ)*M.det)=M.det
  simp [rs,cs]

/-- The entire central symmetric family, with arbitrary pair keys.
This is one algebraic reflection identity, not 36 determinant tests. -/
theorem w8_nested_symmetric_zero (w : ℂ) (r s t u : K) :
    w8NestedAnalyticSum w 0 (w8SymmetricRows r s) (w8SymmetricCols t u)=0 := by
  unfold w8NestedAnalyticSum
  simp only [sub_zero]
  rw [w8_symmetric_minor_even w r s t u (-1),neg_neg]
  unfold w8NestedSine
  ring

/-- Ordered progression of step two and its three other columns.
The row and column sequences are literal, not shape predicates. -/
@[expose] def w8ProgressionRows : Fin 5 → K := ![-4,-2,0,2,4]
/-- Column labels zero, the chosen shift and an opposite pair. -/
@[expose] def w8ProgressionCols (t a : K) : Fin 4 → K := ![0,t,a,-a]

private theorem w8_char_nat_mul {w : ℂ} (hw : IsPrimitiveRoot w 11) (x : K) (n : ℕ) :
    character w 1 ((n : K)*x)=(character w 1 x)^n := by
  induction n with
  | zero => simp [character]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,character_add hw,ih,pow_succ]

private theorem w8_append_vander_complex (a : Fin 4 → ℂ) (v : ℂ) :
    (Matrix.vandermonde (Fin.lastCases v a)).det =
      (Matrix.vandermonde a).det*(∏ i : Fin 4,(v-a i)) := by
  have fl : Fin.lastCases v a = ![a 0,a 1,a 2,a 3,v] := by
    funext i
    fin_cases i <;> rfl
  have f50 : Finset.Ioi (0 : Fin 5) = {1,2,3,4} := by decide
  have f51 : Finset.Ioi (1 : Fin 5) = {2,3,4} := by decide
  have f52 : Finset.Ioi (2 : Fin 5) = {3,4} := by decide
  have f53 : Finset.Ioi (3 : Fin 5) = {4} := by decide
  have f54 : Finset.Ioi (4 : Fin 5) = ∅ := by decide
  have f40 : Finset.Ioi (0 : Fin 4) = {1,2,3} := by decide
  have f41 : Finset.Ioi (1 : Fin 4) = {2,3} := by decide
  have f42 : Finset.Ioi (2 : Fin 4) = {3} := by decide
  have f43 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
  rw [fl,Matrix.det_vandermonde,Matrix.det_vandermonde]
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  simp (disch := decide) [f50,f51,f52,f53,f54,f40,f41,f42,f43]; ring

/-- Actual five-point progression minor has a common prefactor times
the four sine differences from the genuine omitted columns. -/
theorem w8_progression_minor_factor {w : ℂ} (hw : IsPrimitiveRoot w 11)
    (a : Fin 4 → K) :
    ∃ C : ℂ,∀ v : K,w8NestedMinor w w8ProgressionRows a v=
      C*(∏ i : Fin 4,w8NestedSine w (v-a i)) := by
  let χ (x : K) := character w 1 x
  let A := fun i : Fin 4 => χ (2*a i)
  let P := ∏ i : Fin 4,χ (-4*a i)
  let C := (Matrix.vandermonde A).det*P*χ (∑ i : Fin 4,a i)
  refine ⟨C,?_⟩
  intro v
  let b (j : Fin 5) : K := Fin.lastCases v a j
  have entries : (fun i j : Fin 5 => χ (w8ProgressionRows i*b j)) =
      (Matrix.vandermonde (fun j : Fin 5 => χ (2*b j))).transpose*
        Matrix.diagonal (fun j : Fin 5 => χ (-4*b j)) := by
    ext i j
    have ri : w8ProgressionRows i= -4+2*(i.val : K) := by
      fin_cases i <;> decide
    simp only [Matrix.mul_diagonal,Matrix.transpose_apply,Matrix.vandermonde_apply]
    rw [ri]
    have arg : (-4+2*(i.val : K))*b j= -4*b j+(i.val : K)*(2*b j) := by ring
    rw [arg]
    dsimp [χ]
    rw [character_add hw,w8_char_nat_mul hw]
    ring
  have arr : (fun j : Fin 5 => χ (2*b j))=Fin.lastCases (χ (2*v)) A := by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rfl
    · simp only [b,Fin.lastCases_castSucc,A]
  have diag : (∏ j : Fin 5,χ (-4*b j))=P*χ (-4*v) := by
    rw [Fin.prod_univ_castSucc]
    simp only [b,Fin.lastCases_last,Fin.lastCases_castSucc,P]
  have factor (i : Fin 4) : χ (2*v)-χ (2*a i)=
      χ (v+a i)*w8NestedSine w (v-a i) := by
    unfold w8NestedSine
    change χ (2*v)-χ (2*a i)=χ (v+a i)*(χ (v-a i)-χ (-(v-a i)))
    rw [mul_sub]
    dsimp [χ]
    rw [← character_add hw,← character_add hw,
      show (v+a i)+(v-a i)=2*v by ring,
      show (v+a i)+(-(v-a i))=2*a i by ring]
  have phase : χ (-4*v)*(∏ i : Fin 4,χ (v+a i))=χ (∑ i : Fin 4,a i) := by
    simp only [Fin.prod_univ_four,Fin.sum_univ_four]
    dsimp [χ]
    simp only [← character_add hw]
    congr 1
    ring
  rw [w8_nested_minor_literal]
  change Matrix.det (fun i j => χ (w8ProgressionRows i*b j))=_
  rw [entries,Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal,
    arr,w8_append_vander_complex,diag]
  change (Matrix.vandermonde A).det*(∏ i : Fin 4,(χ (2*v)-χ (2*a i)))*
    (P*χ (-4*v))=_
  simp_rw [factor,Finset.prod_mul_distrib]
  dsimp only [C]
  calc
    _ = (Matrix.vandermonde A).det*P*
        (χ (-4*v)*(∏ i : Fin 4,χ (v+a i)))*
        (∏ i : Fin 4,w8NestedSine w (v-a i)) := by ring
    _ = _ := by rw [phase]

/-- For every actual t,a, the two terms are evaluations of the same
odd product of five sine factors at opposite endpoints. This pays all
24 noncentral progression traces without separate determinant tests. -/
theorem w8_nested_progression_zero {w : ℂ} (hw : IsPrimitiveRoot w 11)
    (t a : K) :
    w8NestedAnalyticSum w (-t) w8ProgressionRows (w8ProgressionCols t a)=0 := by
  obtain ⟨C,hC⟩ := w8_progression_minor_factor hw (w8ProgressionCols t a)
  unfold w8NestedAnalyticSum
  rw [hC,hC]
  have read (v : K) :
      (∏ i : Fin 4,w8NestedSine w (v-w8ProgressionCols t a i)) =
        w8NestedSine w v*w8NestedSine w (v-t)*
        w8NestedSine w (v-a)*w8NestedSine w (v+a) := by
    rw [Fin.prod_univ_four]
    change w8NestedSine w (v-0)*w8NestedSine w (v-t)*
      w8NestedSine w (v-a)*w8NestedSine w (v-(-a)) = _
    rw [sub_zero,sub_neg_eq_add]
  rw [read,read]
  rw [show (-1 : K)-(-t)= -(1-t) by ring,
    show (-1 : K)-t= -(1+t) by ring,
    show (-1 : K)-a= -(1+a) by ring,
    show (-1 : K)+a= -(1-a) by ring]
  simp only [sub_neg_eq_add,w8_nested_sine_neg]
  ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.OneRepeat
end
