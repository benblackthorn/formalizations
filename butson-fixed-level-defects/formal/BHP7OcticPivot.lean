module

public import BHP7ScalarPivot
public import BHP7Octic

public section

/- Integer coefficient checks for the two single lanes. Arithmetic on
   Octic uses the supplied operations, not a postulated ring instance. -/
namespace Butson.EightGap.Spin.Octic

variable {I L K : Type} [CommRing K]

/-- Sum four-coordinate values coefficient by coefficient over a finite set. -/
@[expose] def accumulate (s : Finset I) (x : I → Octic) : Octic :=
  ⟨∑ i ∈ s, (x i).n0, ∑ i ∈ s, (x i).n1, ∑ i ∈ s, (x i).n2, ∑ i ∈ s, (x i).n3⟩

theorem eval_accumulate (w : K) (s : Finset I) (x : I → Octic) :
    eval w (accumulate s x) = ∑ i ∈ s, eval w (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h : accumulate ∅ x = integer 0 := by simp [accumulate, integer]
    rw [h, eval_integer]
    simp
  | @insert i s hi ih =>
    have h : accumulate (insert i s) x = add (x i) (accumulate s x) := by
      simp only [accumulate, Finset.sum_insert hi, add]
    rw [h, eval_add, ih, Finset.sum_insert hi]

/-- Bilinear dot product using reduced eighth-root multiplication. -/
@[expose] def dot [Fintype I] (x y : I → Octic) : Octic :=
  accumulate Finset.univ (fun i => mul (x i) (y i))

theorem eval_dot [Fintype I] {w : K} (hw : w^4 = -1) (x y : I → Octic) :
    eval w (dot x y) = ∑ i, eval w (x i) * eval w (y i) := by
  simp only [dot, eval_accumulate, eval_mul hw]

/-- Evaluate every entry of the coefficient matrix at the chosen root. -/
def matrixAt (w : K) (M : Matrix I L Octic) : Matrix I L K :=
  Matrix.of fun i j => eval w (M i j)

theorem single_pass {z : ℂ} (hz : IsPrimitiveRoot z 8) (A : Digits.Table) (b : Bool)
    {r d : ℕ} (e : (Fin r ⊕ Fin d) ≃ Cell) (ρ : Fin r → Cell)
    (N : Matrix (Fin r) (Fin r) Octic) (T : Matrix (Fin r) (Fin d) Octic)
    (m : ℤ) (hm : (m : Exact z) ≠ 0)
    (pivot : ∀ i j, dot (fun k => N i k) (fun k => entry A b (ρ k) (Scaled.piv e j)) =
      if i = j then integer m else integer 0)
    (middle : ∀ i j, dot (fun k => N i k) (fun k => entry A b (ρ k) (Scaled.free e j)) = T i j)
    (schur : ∀ x j, mul (integer m) (entry A b x (Scaled.free e j)) =
      dot (fun i => entry A b x (Scaled.piv e i)) (fun i => T i j)) :
    (Scaled.ordered e ρ (matrixAt (atom z) N) (m : Exact z)).Pass (Digits.singleRows A z b) := by
  apply Scaled.scalar_pass (Digits.singleRows A z b) e ρ
    (matrixAt (atom z) N) (matrixAt (atom z) T) (m : Exact z) hm
  · intro i j
    have h := congrArg (eval (atom z)) (pivot i j)
    by_cases eq : i = j
    · simpa only [ite_eq_left eq, eval_dot (atom_fourth hz), eval_entry hz, eval_integer,
        matrixAt, Matrix.of_apply] using h
    simpa only [ite_eq_right eq, eval_dot (atom_fourth hz), eval_entry hz, eval_integer,
      Int.cast_zero, matrixAt, Matrix.of_apply] using h
  · intro i j
    have h := congrArg (eval (atom z)) (middle i j)
    simpa only [eval_dot (atom_fourth hz), eval_entry hz, matrixAt, Matrix.of_apply] using h
  · intro x j
    have h := congrArg (eval (atom z)) (schur x j)
    simpa only [eval_mul (atom_fourth hz), eval_dot (atom_fourth hz), eval_entry hz,
      eval_integer, matrixAt, Matrix.of_apply] using h

end Butson.EightGap.Spin.Octic
