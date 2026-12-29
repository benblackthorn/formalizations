module

public import BHP6DitaAction
public import BHP6DitaSkew

public section

noncomputable section

namespace BHP6.Dita
open Complex Site
open Skew (Edge)
open scoped BigOperators ComplexConjugate

/-- Select the positive or negative member of the first paired indices. -/
@[expose] def U : Bool → Site
  | false => up
  | true => um

/-- Select the positive or negative member of the second paired indices. -/
@[expose] def V : Bool → Site
  | false => vp
  | true => vm

/-- Ordered endpoints used for the equation on each of the fifteen edges. -/
@[expose] def ends : Edge → Site × Site
  | .Uo p => (U p, o)
  | .Vo q => (V q, o)
  | .so => (s, o)
  | .uu => (up, um)
  | .vv => (vp, vm)
  | .Us p => (U p, s)
  | .Vs q => (V q, s)
  | .UV p q => (U p, V q)

theorem different : ∀ e : Edge, (ends e).1 ≠ (ends e).2 := by
  intro e
  cases e <;> repeat' (rename_i b; cases b)
  all_goals simp [ends, U, V]

theorem orientation (i j : Site) (ne : i ≠ j) :
    ∃ e, ends e = (i,j) ∨ ends e = (j,i) := by
  cases i <;> cases j
  · exact (ne rfl).elim
  · exact ⟨.Uo false, Or.inr rfl⟩
  · exact ⟨.so, Or.inr rfl⟩
  · exact ⟨.Uo true, Or.inr rfl⟩
  · exact ⟨.Vo false, Or.inr rfl⟩
  · exact ⟨.Vo true, Or.inr rfl⟩
  · exact ⟨.Uo false, Or.inl rfl⟩
  · exact (ne rfl).elim
  · exact ⟨.Us false, Or.inl rfl⟩
  · exact ⟨.uu, Or.inl rfl⟩
  · exact ⟨.UV false false, Or.inl rfl⟩
  · exact ⟨.UV false true, Or.inl rfl⟩
  · exact ⟨.so, Or.inl rfl⟩
  · exact ⟨.Us false, Or.inr rfl⟩
  · exact (ne rfl).elim
  · exact ⟨.Us true, Or.inr rfl⟩
  · exact ⟨.Vs false, Or.inr rfl⟩
  · exact ⟨.Vs true, Or.inr rfl⟩
  · exact ⟨.Uo true, Or.inl rfl⟩
  · exact ⟨.uu, Or.inr rfl⟩
  · exact ⟨.Us true, Or.inl rfl⟩
  · exact (ne rfl).elim
  · exact ⟨.UV true false, Or.inl rfl⟩
  · exact ⟨.UV true true, Or.inl rfl⟩
  · exact ⟨.Vo false, Or.inl rfl⟩
  · exact ⟨.UV false false, Or.inr rfl⟩
  · exact ⟨.Vs false, Or.inl rfl⟩
  · exact ⟨.UV true false, Or.inr rfl⟩
  · exact (ne rfl).elim
  · exact ⟨.vv, Or.inl rfl⟩
  · exact ⟨.Vo true, Or.inl rfl⟩
  · exact ⟨.UV false true, Or.inr rfl⟩
  · exact ⟨.Vs true, Or.inl rfl⟩
  · exact ⟨.UV true true, Or.inr rfl⟩
  · exact ⟨.vv, Or.inr rfl⟩
  · exact (ne rfl).elim

/-- Weighted sum of two-step velocity increments around triangles through `i,j`. -/
@[expose] def triangle (c : ℂ) (x : Vel) (i j : Site) : ℂ :=
  ∑ k, S c i k * S c k j * S c j i * ((x i k : ℂ) + (x k j : ℂ))

/-- The triangle sum is purely imaginary with imaginary part twice the symmetric entry. -/
@[expose] def tests (c : ℂ) (p x : Vel) (i j : Site) : Prop :=
  (triangle c x i j).re = 0 ∧ 2 * p i j = (triangle c x i j).im

variable {c : ℂ} {p x : Vel}

theorem tri_flip (h : Polar p x) (i j : Site) :
    triangle c x j i = -conj (triangle c x i j) := by
  unfold triangle
  rw [map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [map_mul, map_add, herm, conj_ofReal, h.skew k j, h.skew i k, ofReal_neg]
  ring

theorem flip (h : Polar p x) (i j : Site) (e : tests c p x j i) :
    tests c p x i j := by
  unfold tests at *
  rw [tri_flip h i j, h.sym i j] at e
  simpa using e

theorem residual (c : ℂ) (p x : Vel) (i j : Site) :
    rightSide c (film c p) (film c x) i j =
      2 * S c i j * (p i j : ℂ) +
      I * ∑ k, S c i k * S c k j * ((x i k : ℂ) + (x k j : ℂ)) := by
  unfold rightSide
  rw [two_mul, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
    Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  · simp only [film, Matrix.of_apply]; ring
  · apply Finset.sum_congr rfl
    intro k _
    simp only [J, film, Matrix.of_apply]
    ring

theorem residual_diag (h : Polar p x) (i : Site) :
    rightSide c (film c p) (film c x) i i = 0 := by
  rw [residual, diagonal]
  have zz : (∑ k, S c i k * S c k i * ((x i k : ℂ) + (x k i : ℂ))) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    rw [h.skew i k, ofReal_neg, add_neg_cancel, mul_zero]
  rw [zz]
  ring

theorem corner (hc : c * conj c = 1) (p x : Vel) {i j : Site} (ne : i ≠ j) :
    rightSide c (film c p) (film c x) i j * S c j i =
      2 * (p i j : ℂ) + I * triangle c x i j := by
  rw [residual, add_mul]
  congr 1
  · calc
      _ = 2 * (p i j : ℂ) * (S c i j * S c j i) := by ring
      _ = _ := by rw [against hc ne, mul_one]
  · rw [mul_assoc, Finset.sum_mul]
    unfold triangle
    apply congrArg (fun z : ℂ => I * z)
    apply Finset.sum_congr rfl
    intro k _
    ring

theorem edge_iff (hc : c * conj c = 1) (p x : Vel) {i j : Site} (ne : i ≠ j) :
    rightSide c (film c p) (film c x) i j = 0 ↔ tests c p x i j := by
  have nz : S c j i ≠ 0 := by
    intro h
    have e := against hc ne
    rw [h, mul_zero] at e
    exact zero_ne_one e
  have real_test (v : ℝ) (z : ℂ) : 2 * (v : ℂ) + I * z = 0 ↔
      z.re = 0 ∧ 2*v = z.im := by
    have re : (2 * (v : ℂ) + I * z).re = 2*v - z.im := by
      simp [Complex.mul_re]; ring
    have im : (2 * (v : ℂ) + I * z).im = z.re := by
      simp [Complex.mul_im]
    rw [Complex.ext_iff, re, im, zero_re, zero_im, sub_eq_zero]
    exact and_comm
  unfold tests
  rw [← real_test (p i j) (triangle c x i j), ← corner hc p x ne, mul_eq_zero]
  simp [nz]

theorem all_edges (hc : c * conj c = 1) (h : Polar p x) :
    rightSide c (film c p) (film c x) = 0 ↔
    ∀ e : Edge, tests c p x (ends e).1 (ends e).2 := by
  constructor
  · intro z e
    rw [← edge_iff hc p x (different e), z, Matrix.zero_apply]
  · intro good
    apply Matrix.ext
    intro i j
    by_cases eq : i = j
    · subst j; exact residual_diag h i
    rw [Matrix.zero_apply, edge_iff hc p x eq]
    obtain ⟨e, he | he⟩ := orientation i j eq
    · simpa only [he] using good e
    · exact flip h i j (by simpa only [he] using good e)

end BHP6.Dita
