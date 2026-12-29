module

public import BHKarlssonBlocks

import BHKarlssonGram

public section

noncomputable section

namespace BHKarlsson

open BHT11Amplify (hadamard)
open scoped Matrix ComplexConjugate

private theorem first_cross {A B : Small} (h : A + B = -top 1) {x u : ℂ}
    (hx : Phase x) (hu : Phase u) (y : ℂ) :
    side y * (top 1)ᴴ + cell A x y * (top x)ᴴ + cell B u y * (top u)ᴴ = 0 := by
  have t : (top 1)ᴴ = top 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [top]
  rw [t, cell_top _ hx, cell_top _ hu, add_assoc, ← Matrix.mul_add, h]
  simp

private theorem cross_sum {A B : Small} (ha : Gram A) (hb : Gram B)
    (h : A + B = -top 1) : A * Bᴴ + B * Aᴴ = -((2 : ℂ) • (1 : Small)) := by
  have e := congrArg (fun M : Small => M * Mᴴ) h
  have f : Gram (top 1) := top_gram (by simp [Phase])
  unfold Gram at ha hb f
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_neg, Matrix.mul_add,
    Matrix.add_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, ha, hb, f] at e
  apply add_left_cancel (a := (2 : ℂ) • (1 : Small) + (2 : ℂ) • (1 : Small))
  calc
    _ = ((2 : ℂ) • (1 : Small) + B * Aᴴ) + (A * Bᴴ + (2 : ℂ) • (1 : Small)) := by abel
    _ = (2 : ℂ) • (1 : Small) := e
    _ = _ := by abel

private theorem last_cross {A B : Small} (ha : Gram A) (hb : Gram B)
    (h : A + B = -top 1) {x u : ℂ} (hx : Phase x) (hu : Phase u) (y v : ℂ) :
    side y * (side v)ᴴ + cell A x y * (cell B x v)ᴴ +
      cell B u y * (cell A u v)ᴴ = 0 := by
  rw [cell_cross _ _ hx, cell_cross _ _ hu, add_assoc, ← smul_add, ← Matrix.add_mul,
    ← Matrix.mul_add, cross_sum ha hb h, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one,
    Matrix.neg_mul, Matrix.smul_mul, smul_neg]
  norm_num [smul_smul]

private theorem block_sum (a b : ℂ) : core a b + core (-1-a) (-1-b) = -top 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [core, top]

private theorem orthogonal_blocks {p : Parameters} (hp : Valid p) (i k : Fin 3)
    (ne : i ≠ k) : (∑ s, blocks p i s * (blocks p k s)ᴴ) = 0 := by
  have lower (r t : Fin 3) (lt : t < r) :
      (∑ s, blocks p r s * (blocks p t s)ᴴ) = 0 := by
    rw [Fin.sum_univ_three]
    fin_cases r <;> fin_cases t <;> try exact False.elim (by revert lt; decide)
    · exact first_cross (block_sum p.a p.b) hp.x hp.u p.y
    · exact first_cross ((add_comm _ _).trans (block_sum p.a p.b)) hp.x hp.u p.v
    · exact last_cross (core_gram hp.b) (core_gram hp.a)
        ((add_comm _ _).trans (block_sum p.a p.b)) hp.x hp.u p.v p.y
  rcases lt_or_gt_of_ne ne with lt | gt
  · have e := congrArg Matrix.conjTranspose (lower k i lt)
    simpa only [Fin.sum_univ_three, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] using e
  · exact lower i k gt

private theorem blocks_off {p : Parameters} (hp : Valid p) (r t : Fin 3 × Fin 2)
    (ne : r ≠ t) :
    (∑ s : Fin 3 × Fin 2, blocks p r.1 s.1 r.2 s.2 * conj (blocks p t.1 s.1 t.2 s.2)) = 0 := by
  rw [Fintype.sum_prod_type]
  by_cases e : r.1 = t.1
  · rw [e]
    exact Finset.sum_eq_zero fun s _ =>
      (block_hadamard hp t.1 s).2.2 r.2 t.2 (fun f => ne (Prod.ext e f))
  · have h := congrArg (fun M : Small => M r.2 t.2) (orthogonal_blocks hp r.1 t.1 e)
    simpa only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.zero_apply, Complex.star_def] using h

private theorem assemble_hadamard (c : Bool) {p : Parameters} (hp : Valid p) :
    hadamard (Matrix.of (assemble c p)) := by
  have unit (i j : Fin 6) : assemble c p i j * conj (assemble c p i j) = 1 := by
    obtain ⟨r,rfl⟩ := (rowIndex c).surjective i
    obtain ⟨s,rfl⟩ := (colIndex c).surjective j
    rw [assemble_entry]
    exact (block_hadamard hp _ _).1 _ _
  refine ⟨unit, fun i => ?_, fun i k ne => ?_⟩
  · simp only [Matrix.of_apply, unit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · obtain ⟨r,rfl⟩ := (rowIndex c).surjective i
    obtain ⟨t,rfl⟩ := (rowIndex c).surjective k
    rw [← (colIndex c).sum_comp]
    simp only [Matrix.of_apply, assemble_entry]
    exact blocks_off hp r t (fun e => ne (congrArg _ e))

theorem marked_assemble (c : Bool) {p : Parameters} (hp : Valid p) :
    Marked c (assemble c p) := by
  refine ⟨assemble_hadamard c hp, fun i => ?_, fun j => ?_, fun u v => ?_⟩
  · obtain ⟨⟨r,t⟩,rfl⟩ := (rowIndex c).surjective i
    rw [show (0 : Fin 6) = colIndex c (0,0) by cases c <;> rfl, assemble_entry]
    fin_cases r <;> fin_cases t <;> rfl
  · obtain ⟨⟨r,t⟩,rfl⟩ := (colIndex c).surjective j
    rw [show (0 : Fin 6) = rowIndex c (0,0) by cases c <;> rfl, assemble_entry]
    fin_cases r <;> fin_cases t <;> rfl
  · rw [tile_assemble]
    exact block_hadamard hp u v

end BHKarlsson
end
