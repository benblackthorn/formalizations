/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Bareiss.GaussJordanInvariant
public import HadamardCount.Listing.Bareiss.GaussJordanTable
public import HadamardCount.Listing.Bareiss.Returns
import HadamardCount.Listing.Bareiss.GaussJordanRun
public import HadamardCount.Listing.Bareiss.BareissWidth
public import HadamardCount.Listing.Bareiss.Geometry

/-!
# The Gauss-Jordan loop

`stage G I h` is the augmented table with the contents `entry` after `k` pivots. When every
leading principal minor of the pivot rows is positive, each `gaussJordanStep` takes one stage
to the next (`run_one`), and the loop over all `r` pivots ends with the determinant of
`G[I,I]` as denominator and the Cramer numerators in the right block (`loop_run_pos`).
`loop_run` takes the positivity from pivot rows of a realization that are linearly
independent, and `entry_fits` shows that every intermediate entry fits the coefficient width.
-/

public section


noncomputable section
namespace HadamardCount.Listing.Bareiss.GaussJordan
open Matrix Elimination
variable {m n r k : ℕ}

/-- Augmented `r × (r + m)` table holding `entry G I h` after `k` Gauss-Jordan pivots. -/
@[expose] def stage (G : ZMat m m) (I : Fin r → Fin m) (h : k≤r) : ℕ → ℕ → ℤ :=
  augmentedTable (fun i j => entry G I h i (augCol I j))

theorem stage_at (G : ZMat m m) (I : Fin r → Fin m) (h : k≤r)
    {i j : ℕ} (hi : i<r) (hj : j<r+m) :
    stage G I h i j = entry G I h ⟨i,hi⟩ (augCol I ⟨j,hj⟩) :=
  augmented_at _ hi hj

theorem entry_fits (G : ZMat m m) (I : Fin r → Fin m) (hr:r≤m) (h : k≤r)
    (i : Fin r) (j : Fin m) : (entry G I h i j).natAbs≤2^(coeffBits m n (gramBits G)) :=
      by
  unfold entry
  split
  next hi =>
    unfold cramerCoeff
    rw [cramer_apply]
    apply determinant_fits _ (by simp; omega)
    intro x y
    by_cases he : y=⟨i.val,hi⟩
    · subst y; rw [Matrix.updateCol_self]; apply input_entry_fits
    · rw [Matrix.updateCol_ne he]; exact input_entry_fits G _ _
  next hi =>
    unfold singleMinor
    exact input_minor_fits G _ _ (by simp; omega)

/-- The denominator and the Cramer numerators fit `minorBits m (gramBits G)` bits. This bound
is smaller than the coefficient width that elimination needs, and leaves room in that width
for the products and sums of the certificate check. -/
theorem output_widths (G : ZMat m m) (I : Fin r → Fin m) (hr : r≤m) :
    (G.submatrix I I).det.natAbs ≤ 2^(minorBits m (gramBits G)) ∧
    ∀ (j : Fin m) (a : Fin r), (cramerCoeff G I j a).natAbs ≤ 2^(minorBits m (gramBits G)) :=
      by
  constructor
  · exact determinant_fits_exact _ (by simp; omega) (fun x y => input_entry_fits G (I x) (I y))
  · intro j a
    unfold cramerCoeff
    rw [cramer_apply]
    apply determinant_fits_exact _ (by simp; omega)
    intro x y
    by_cases e : y=a
    · subst y; rw [Matrix.updateCol_self]; exact input_entry_fits G _ _
    · rw [Matrix.updateCol_ne e]; exact input_entry_fits G _ _

theorem den_pos (A : ZMat m n) (I : Fin r → Fin m)
    (li : LinearIndependent ℝ (realRow A ∘ I)) (h : k≤r) :
    0<den (rowGram A) I h := by
  have hs : LinearIndependent ℝ (realRow A ∘ take I h) :=
    li.comp (Fin.castLE h) (Fin.castLE_injective h)
  exact lt_of_le_of_ne (principal_nonnegative A _) (Ne.symm ((principal_ne_iff A _).2 hs))

theorem aug_left (I : Fin r → Fin m) {x:ℕ} (h:x<r) (hj:x<r+m) :
    augCol I ⟨x,hj⟩=I ⟨x,h⟩ := by simp [augCol,h]

theorem stage_zero (G : ZMat m m) (I : Fin r → Fin m) :
    stage G I (Nat.zero_le r) = augmentedTable (fun i j => G (I i) (augCol I j)) := by
  unfold stage
  congr 1
  funext i j
  simp only [entry,Nat.not_lt_zero,dite_false]
  exact empty_cell G _ _ _

theorem stage_full (G : ZMat m m) (I : Fin r → Fin m) :
    stage G I (le_refl r) = augmentedTable (fun i j => cramerCoeff G I (augCol I j) i) := by
  unfold stage
  congr 1
  funext i j
  rw [entry,dite_eq_left i.isLt]
  rfl

theorem pivot_value (G : ZMat m m) (I : Fin r → Fin m) (h : k<r) :
    stage G I h.le k k = den G I (show k+1≤r from h) := by
  rw [stage_at _ _ _ h (show k<r+m from by omega),aug_left _ h,den_next,entry,
    dite_eq_right (Nat.lt_irrefl k)]

theorem run_one (G : ZMat m m) (I : Fin r → Fin m) (hr:r≤m)
    (pos : ∀ {q : ℕ} (leq:q≤r), 0<den G I leq) (h:k<r)
    (u : Grid m (coeffBits m n (gramBits G)) × Word (coeffBits m n (gramBits G)))
    (hu : u.2.val=den G I h.le) (rep : Represents u.1 r (r+m) (stage G I h.le)) :
    ∃ v, Returns (gaussJordanStep r k u) v ∧ v.2.val=den G I (show k+1≤r from h) ∧
      Represents v.1 r (r+m) (stage G I (show k+1≤r from h)) := by
  have hk : k<r+m := by omega
  have hd : den G I h.le ≠ 0 := ne_of_gt (pos h.le)
  have hp := pos (show k+1≤r from h)
  obtain ⟨v, ret, rv, denv⟩ :=
    step_run u hr h (stage G I h.le) (stage G I (show k+1≤r from h)) rep
    (by rw [pivot_value G I h]; exact hp) (hu.symm ▸ hd) (by
      intro j hj
      simp only [stage_at G I _ h hj]
      exact pivot_same _ _ _ _) (by
        intro i hi hik j hj
        simp only [stage_at G I _ h hk,stage_at G I _ hi hj,stage_at G I _ hi hk,
          stage_at G I _ h hj,aug_left I h hk,hu]
        exact next_identity G I h ⟨i,hi⟩ hik _ hd) (by
          intro i hi j hj
          rw [stage_at _ _ _ hi hj]
          exact entry_fits _ _ hr _ _ _)
  exact ⟨v,ret,denv.trans (pivot_value G I h),rv⟩

theorem loop_run_pos (G : ZMat m m) (I : Fin r → Fin m) (hr:r≤m)
    (pos : ∀ {q : ℕ} (leq:q≤r), 0<den G I leq)
    (X : Grid m (coeffBits m n (gramBits G)))
    (rep : Represents X r (r+m) (augmentedTable (fun i j => G (I i) (augCol I j)))) :
    ∃ Y, Returns (loop (gaussJordanStep r) r (X,Word.one _)) Y ∧
      Y.2.val=(G.submatrix I I).det ∧
      Represents Y.1 r (r+m) (augmentedTable (fun i j => cramerCoeff G I (augCol I j) i)) := by
  let State := Grid m (coeffBits m n (gramBits G)) × Word (coeffBits m n (gramBits G))
  let Inv (k:ℕ) (u:State) :=
    ∀ h:k≤r, u.2.val=den G I h ∧ Represents u.1 r (r+m) (stage G I h)
  have init : Inv 0 (X,Word.one _) := by
    intro h
    refine ⟨(empty_den G _).symm,?_⟩
    rw [stage_zero]; exact rep
  obtain ⟨Y,hY,atEnd⟩ := loop_preserves (gaussJordanStep r) Inv (X,Word.one _) r init (by
    intro k hk u f
    obtain ⟨d,t⟩ := f hk.le
    obtain ⟨v,ret,d',t'⟩ := run_one (n:=n) G I hr pos hk u d t
    exact ⟨v,ret,fun _ => ⟨d',t'⟩⟩)
  obtain ⟨d,t⟩ := atEnd le_rfl
  rw [stage_full] at t
  exact ⟨Y,hY,d,t⟩

theorem loop_run (A : ZMat m n) (I : Fin r → Fin m) (hr:r≤m)
    (li : LinearIndependent ℝ (realRow A ∘ I))
    (X : Grid m (coeffBits m n (gramBits (rowGram A))))
    (rep : Represents X r (r+m) (augmentedTable (fun i j => rowGram A (I i) (augCol I j)))) :
    ∃ Y, Returns (loop (gaussJordanStep r) r (X,Word.one _)) Y ∧
      Y.2.val=((rowGram A).submatrix I I).det ∧
      Represents Y.1 r (r+m)
        (augmentedTable (fun i j => cramerCoeff (rowGram A) I (augCol I j) i)) :=
  loop_run_pos (n:=n) (rowGram A) I hr (fun h => den_pos A I li h) X rep

end HadamardCount.Listing.Bareiss.GaussJordan
