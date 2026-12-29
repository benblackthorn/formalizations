module

public import BHP9GridSample
public import BHP9CircleRays
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Matrix.Adjugate

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/- A one-way test on the returned, unsplit minor. No field map out of ℝ. -/
noncomputable section
namespace BHP9.Packing.Place13

/-- Quadratic integers of the form `a+b√3`. -/
abbrev Quad := Zsqrtd 3
/-- Residue field used to establish independence of the fifteen sampled directions. -/
abbrev F := ZMod 13
/-- Primality of thirteen gives a residue field for the tangent calculation. -/
local instance prime13 : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- Reduce quadratic integers modulo thirteen by sending `√3` to nine. -/
def modPlace : Quad →+* F :=
  Zsqrtd.lift (d := 3) ⟨(9 : F), by decide⟩

/-- Embed the quadratic integers in the reals using the positive square root of three. -/
def realPlace : Quad →+* ℝ :=
  Zsqrtd.lift (d := 3) ⟨Real.sqrt 3, by
    rw [← pow_two, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num⟩

theorem mod_value (a b : ℤ) : modPlace ⟨a,b⟩ = (a : F) + (b : F) * 9 := by rfl

theorem real_value (a b : ℤ) :
    realPlace ⟨a,b⟩ = (a : ℝ) + (b : ℝ) * Real.sqrt 3 := by rfl

theorem faithful : Function.Injective realPlace := by
  unfold realPlace
  apply Zsqrtd.lift_injective
  intro n h
  have no : ∀ x : ZMod 4, (3 : ZMod 4) ≠ x * x := by decide
  apply no (n : ZMod 4)
  simpa using congrArg (fun z : ℤ => (z : ZMod 4)) h

/-- Quadratic-integer numerator together with an integer denominator. -/
structure Entry where
  /-- Numerator in the basis `1, √3`. -/
  num : Quad
  /-- Integral denominator used at both the real and finite places. -/
  den : ℤ

/-- Square table of fractions with quadratic-integer numerators. -/
abbrev Grid (ι : Type*) := ι × ι → Entry

variable {ι : Type*}

/-- Every denominator is positive and remains nonzero modulo thirteen. -/
@[expose] def Valid (v : Grid ι) : Prop :=
  ∀ p, 0 < (v p).den ∧ ((v p).den : F) ≠ 0

/-- Clearing each denominator gives the corresponding numerator at the real embedding. -/
@[expose] def Reads (v : Grid ι) (A : Matrix ι ι ℝ) : Prop :=
  ∀ i j, ((v (i,j)).den : ℝ) * A i j = realPlace (v (i,j)).num

/-- Matrix of reduced fractions under the map sending `√3` to nine modulo thirteen. -/
@[expose] def residue (v : Grid ι) : Matrix ι ι F :=
  Matrix.of fun i j => modPlace (v (i,j)).num / ((v (i,j)).den : F)

variable [Fintype ι]

/-- Product of all denominators of the grid. -/
def total (v : Grid ι) : ℤ := ∏ p, (v p).den

theorem unit_product (v : Grid ι) (hv : Valid v) : (total v : F) ≠ 0 := by
  rw [total, Int.cast_prod, Finset.prod_ne_zero_iff]
  exact fun p _ => (hv p).2

variable [DecidableEq ι]

/-- Product of every grid denominator except the one at the chosen cell. -/
def others (v : Grid ι) (p : ι × ι) : ℤ :=
  ∏ t ∈ Finset.univ.erase p, (v t).den

/-- Quadratic-integer matrix obtained by clearing the global product of denominators. -/
def cleared (v : Grid ι) : Matrix ι ι Quad :=
  Matrix.of fun i j => (others v (i,j) : Quad) * (v (i,j)).num

theorem eval_det {R : Type*} [CommRing R] (v : Grid ι) (f : Quad →+* R)
    (A : Matrix ι ι R)
    (h : ∀ i j, ((v (i,j)).den : R) * A i j = f (v (i,j)).num) :
    f (cleared v).det = (total v : R) ^ Fintype.card ι * A.det := by
  have eq : f.mapMatrix (cleared v) = (total v : R) • A := by
    apply Matrix.ext
    intro i j
    have prod : others v (i,j) * (v (i,j)).den = total v :=
      Finset.prod_erase_mul Finset.univ (fun t => (v t).den) (Finset.mem_univ (i,j))
    change f ((others v (i,j) : Quad) * (v (i,j)).num) = (total v : R) * A i j
    rw [map_mul, map_intCast, ← h i j, ← mul_assoc, ← Int.cast_mul, prod]
  rw [RingHom.map_det, eq, Matrix.det_smul]

theorem reduced_det (v : Grid ι) (hv : Valid v) :
    modPlace (cleared v).det = (total v : F) ^ Fintype.card ι * (residue v).det := by
  apply eval_det v modPlace (residue v)
  intro i j
  change ((v (i,j)).den : F) * (modPlace (v (i,j)).num / ((v (i,j)).den : F)) = _
  rw [mul_comm, div_mul_cancel₀ _ (hv (i,j)).2]

theorem det_ne (v : Grid ι) (hv : Valid v) (A : Matrix ι ι ℝ)
    (read : Reads v A) (live : (residue v).det ≠ 0) : A.det ≠ 0 := by
  intro h
  have hr := eval_det v realPlace A read
  rw [h, mul_zero] at hr
  have zero : (cleared v).det = 0 := faithful (hr.trans realPlace.map_zero.symm)
  have hf := reduced_det v hv
  rw [zero, map_zero] at hf
  exact (mul_ne_zero (pow_ne_zero _ (unit_product v hv)) live) hf.symm

theorem inverse (v : Grid ι) (hv : Valid v) (A : Matrix ι ι ℝ)
    (read : Reads v A) (live : (residue v).det ≠ 0) :
    A * (A.det⁻¹ • A.adjugate) = 1 := by
  rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul,
    inv_mul_cancel₀ (det_ne v hv A read live), one_smul]

open Butson.SheetMeasure.Physical (Balanced)

theorem returned {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {ζ : ℂ}
    (H : Matrix I I ℂ) (hz : IsPrimitiveRoot ζ 12)
    (ht : ∀ i j, H i j ^ 12 = 1) (hb : Balanced H)
    (w : Fin 15 → List (ZMod 12)ˣ) (b : Fin 15 → Bool)
    (p : Fin 15 → (I × I) × (I × I)) (im : Fin 15 → Bool)
    (v : Grid (Fin 15)) (hv : Valid v)
    (read : Reads v (sample (rays H hz ht hb w b) p im)) (live : (residue v).det ≠ 0) :
    ∃ Q : Matrix (Fin 15) (Fin 15) ℝ, sample (rays H hz ht hb w b) p im * Q = 1 :=
  ⟨_, inverse v hv _ read live⟩

end BHP9.Packing.Place13
end
