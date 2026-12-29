module

public import BHP6DitaStatement
public import BHMainTangentCore

public section

noncomputable section

namespace BHP6.Dita
open Complex
open BHMain.Exceptional
open scoped BigOperators ComplexConjugate

open Site

/-- Each label occurs in the finite sum defining the velocities. -/
instance instFintypeSite : Fintype Site where
  elems := positions
  complete := by intro i; cases i <;> simp [positions]

/-- Real velocities of the 36 entry phases of a Diţă matrix. -/
abbrev Vel := Matrix Site Site ℝ

/-- Zero-diagonal Hermitian matrix encoding the variable phases of the Diţă family. -/
@[expose] def S (c : ℂ) : Mat := Matrix.of <| six
  (six 0 1 1 1 1 1)
  (six 1 0 1 (-1) (-c) c)
  (six 1 1 0 1 (-1) (-1))
  (six 1 (-1) 1 0 c (-c))
  (six 1 (-conj c) (-1) (conj c) 0 1)
  (six 1 (conj c) (-1) (-conj c) 1 0)

/-- Phase correction by `i` at the origin and one at the other positions. -/
def phase (j : Site) : ℂ := if j = o then I else 1
/-- Multiply the zero-diagonal Hermitian matrix by `i`. -/
@[expose] def J (c : ℂ) : Mat := Matrix.of fun i j => I * S c i j
/-- Shift the skew-Hermitian matrix by the negative identity. -/
@[expose] def W (c : ℂ) : Mat := -1 + J c
/-- Adjoint of the shifted skew-Hermitian matrix. -/
@[expose] def back (c : ℂ) : Mat := -1 - J c

theorem sum_site (f : Site → ℂ) :
    (∑ j, f j) = f o + (f up + (f s + (f um + (f vp + f vm)))) := by
  have order : (Finset.univ : Finset Site) = {o, up, s, um, vp, vm} := by
    apply Finset.ext
    intro j
    cases j <;> simp
  rw [order]
  simp

theorem phase_unit (j : Site) : phase j * conj (phase j) = 1 := by
  cases j <;> simp [phase]

theorem same_board (c : ℂ) : gauge (board c) phase phase = W c := by
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;>
    simp [gauge, phase, board, W, J, S, six]

theorem same_space {K : Type} [Field K] (σ : K →+* ℂ) (c : ℂ) :
    space σ (board c) = space σ (W c) := by
  rw [← same_board]
  exact (gauge_space σ (board c) phase_unit phase_unit).symm

theorem diagonal (c : ℂ) (i : Site) : S c i i = 0 := by
  cases i <;> rfl

theorem herm (c : ℂ) (i j : Site) : conj (S c i j) = S c j i := by
  cases i <;> cases j <;> simp [S, six]

theorem reverse (c : ℂ) (i j : Site) : conj (W c i j) = back c j i := by
  simp only [W, back, J, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.of_apply, Matrix.one_apply, map_neg, map_add, map_mul, conj_I, herm]
  by_cases h : i = j
  · subst j; simp [sub_eq_add_neg]
  · simp [h, Ne.symm h, sub_eq_add_neg]

theorem against {c : ℂ} (hc : c * conj c = 1) {i j : Site} (ne : i ≠ j) :
    S c i j * S c j i = 1 := by
  have hc' : conj c * c = 1 := (mul_comm _ _).trans hc
  cases i <;> cases j <;> simp_all [S, six]

theorem square {c : ℂ} (hc : c * conj c = 1) : S c * S c = 5 := by
  have hc' : conj c * c = 1 := (mul_comm _ _).trans hc
  have five : (5 : Mat) = 1+1+1+1+1 := by norm_num
  rw [five]
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, sum_site]
  cases i <;> cases j <;> simp [S, six, hc, hc'] <;> ring

theorem skew_square {c : ℂ} (hc : c * conj c = 1) : J c * J c = -5 := by
  rw [← square hc]
  apply Matrix.ext
  intro i j
  rw [Matrix.neg_apply, Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  change I * S c i k * (I * S c k j) = -(S c i k * S c k j)
  rw [show I * S c i k * (I * S c k j) = I^2 * (S c i k * S c k j) by ring,
    I_sq, neg_one_mul]

end BHP6.Dita
