module

public import BHP9FreshOrbit
public import BHP9FreshPlaces
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Fintype.Prod

public section

namespace BHP9.Fresh.Scan
open Orbit
open scoped Matrix ComplexConjugate

/-- Matrix of integral twelfth-root expressions indexed by pairs of seed cells. -/
abbrev Raw := Cell → Cell → Co
/-- One row of twelfth-root expressions for each of the four representative cells. -/
abbrev Bank := Fin 4 → Cell → Co
/-- Complex matrices acting on the 36 seed phase coordinates. -/
abbrev Mat := Matrix Cell Cell ℂ

/-- Recover all rows by applying the same symmetry to each row cell and its column argument. -/
@[expose] def expand (B : Bank) (p q : Cell) : Co :=
  B (which p) (turn (route p) q)

/-- Evaluate every matrix entry at a selected primitive twelfth root. -/
@[expose] noncomputable def view (k : K) (X : Raw) : Mat :=
  Matrix.of fun p q => read k (X p q)

/-- Simultaneous permutation of both cell indices leaves every entry unchanged. -/
@[expose] def stable (X : Mat) : Prop := ∀ (t : Move) (p q : Cell), X (turn t p) (turn t q) = X p q

theorem stable_mul {X Y : Mat} (a : stable X) (b : stable Y) : stable (X * Y) := by
  intro t p q
  simp only [Matrix.mul_apply]
  calc
    _ = ∑ j : Cell, X (turn t p) (turn t j) * Y (turn t j) (turn t q) :=
      (Equiv.sum_comp (turn t) (fun j => X (turn t p) j * Y j (turn t q))).symm
    _ = _ := by simp only [a t, b t]

theorem stable_adj {X : Mat} (h : stable X) : stable Xᴴ := by
  intro t p q
  simp only [Matrix.conjTranspose_apply, h t]

theorem stable_add {X Y : Mat} (h : stable X) (g : stable Y) : stable (X+Y) := by
  intro t p q
  simp only [Matrix.add_apply, h t, g t]

theorem stable_sub {X Y : Mat} (h : stable X) (g : stable Y) : stable (X-Y) := by
  intro t p q
  simp only [Matrix.sub_apply, h t, g t]

theorem stable_smul (c : ℂ) {X : Mat} (h : stable X) : stable (c • X) := by
  intro t p q
  simp only [Matrix.smul_apply, h t]

theorem stable_one : stable (1 : Mat) := by
  intro t p q
  by_cases h : p = q
  · subst q
    simp
  · have h' : turn t p ≠ turn t q := fun e => h ((turn t).injective e)
    simp [h, h']

theorem readback (k : K) (B : Bank) (X : Mat) (fixed : stable X)
    (row : ∀ i j, read k (B i j) = X (rep i) j) : view k (expand B) = X := by
  apply Matrix.ext
  intro p q
  change read k (B (which p) (turn (route p) q)) = X p q
  rw [row, ← covers p]
  exact fixed (route p) p q

/-- Add two matrices entrywise in the twelfth-root power basis. -/
@[expose] def plus (A B : Raw) : Raw := fun p q => Co.plus (A p q) (B p q)
/-- Subtract two matrices by negating the coefficients of the second. -/
@[expose] def minus (A B : Raw) : Raw := fun p q => Co.plus (A p q) (Co.times (-1) (B p q))
/-- Multiply all coefficient vectors of the matrix by an integer. -/
@[expose] def scale (c : ℤ) (A : Raw) : Raw := fun p q => Co.times c (A p q)
/-- Constant integral multiple of the identity on seed cells. -/
@[expose] def diag (c : ℤ) : Raw := fun p q => Co.int (if p=q then c else 0)
/-- Transpose the matrix and conjugate every twelfth-root expression. -/
@[expose] def starTable (A : Raw) : Raw := fun p q => Co.adj (A q p)

theorem view_plus (k : K) (A B : Raw) :
    view k (plus A B) = view k A + view k B := by
  apply Matrix.ext
  intro p q
  simp only [view, plus, Matrix.add_apply, Matrix.of_apply, read_plus]

theorem view_minus (k : K) (A B : Raw) :
    view k (minus A B) = view k A - view k B := by
  apply Matrix.ext
  intro p q
  simp [view, minus, read_plus, read_times, sub_eq_add_neg]

theorem view_scale (k : K) (c : ℤ) (A : Raw) :
    view k (scale c A) = (c:ℂ) • view k A := by
  apply Matrix.ext
  intro p q
  simp only [view, scale, Matrix.smul_apply, Matrix.of_apply, read_times, smul_eq_mul]

theorem view_diag (k : K) (c : ℤ) :
    view k (diag c) = (c:ℂ) • (1:Mat) := by
  apply Matrix.ext
  intro p q
  by_cases h : p=q <;> simp [view, diag, read_int, h]

theorem view_star (k : K) (A : Raw) : view k (starTable A) = (view k A)ᴴ := by
  apply Matrix.ext
  intro p q
  simp only [view, starTable, Matrix.of_apply, Matrix.conjTranspose_apply,
    Complex.star_def, read_adj]

/-- Sum an exact expression over all 36 seed cells. -/
@[expose] def total (f : Cell → Co) : Co := Co.addSix fun i => Co.addSix fun j => f (i,j)

theorem read_total (k : K) (f : Cell → Co) :
    read k (total f) = ∑ p : Cell, read k (f p) := by
  simp only [total, read_six, Fintype.sum_prod_type]

/-- Trace in the twelfth-root coefficient ring. -/
@[expose] def trace (A : Raw) : Co := total fun p => A p p

theorem read_trace (k : K) (A : Raw) : read k (trace A) = (view k A).trace := by
  simp only [trace, read_total, Matrix.trace, Matrix.diag_apply, view, Matrix.of_apply]

/-- One entry of a matrix product computed in the coefficient ring. -/
@[expose] def dot (A B : Raw) (p q : Cell) : Co := total fun r => Co.mul (A p r) (B r q)

theorem read_dot (k : K) (A B : Raw) (p q : Cell) :
    read k (dot A B p q) = (view k A * view k B) p q := by
  simp only [dot, read_total, read_mul, Matrix.mul_apply, view, Matrix.of_apply]

/-- The proposed rows agree with the matrix product at all representative cells. -/
@[expose] def Cells (A B : Raw) (C : Bank) : Prop := ∀ i q, dot A B (rep i) q = C i q

theorem product (k : K) {A B : Raw} {C : Bank} (ha : stable (view k A))
    (hb : stable (view k B)) (ok : Cells A B C) :
    view k (expand C) = view k A * view k B := by
  apply readback _ _ _ (stable_mul ha hb)
  intro i q
  rw [← ok i q, read_dot]

theorem zero_product (k : K) {A B : Raw} (ha : stable (view k A))
    (hb : stable (view k B)) (ok : Cells A B (fun _ _ => Co.int 0)) :
    view k A * view k B = 0 := by
  rw [← product k ha hb ok]
  apply Matrix.ext
  intro p q
  simp [view, expand, read_int]

end BHP9.Fresh.Scan
