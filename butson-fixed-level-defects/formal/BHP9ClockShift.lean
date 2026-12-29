module

public import BHC5OrdinaryTrace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

public section

/- Ordered tensor shift. No simultaneous diagonalization, no assumption
   that distinct letters commute, and no choice of a label at each slot. -/
noncomputable section
namespace BHP9.Clock
open Butson.SheetMeasure.Moments (tensor)

variable {I U : Type} {m n : ℕ}

/-- Initial segment of length `m` in a word of length `m+n`. -/
private def front (m n : ℕ) (x : Fin (m+n) → I) : Fin m → I :=
  fun i => x (Fin.castAdd n i)

/-- Final segment of length `n` in a word of length `m+n`. -/
private def back (m n : ℕ) (x : Fin (m+n) → I) : Fin n → I :=
  fun i => x (Fin.natAdd m i)

/-- Identify pairs of consecutive words with their concatenations. -/
private def join (I : Type) (m n : ℕ) :
    ((Fin m → I) × (Fin n → I)) ≃ (Fin (m+n) → I) where
  toFun p := Fin.append p.1 p.2
  invFun x := (front m n x, back m n x)
  left_inv p := by
    apply Prod.ext
    · exact funext (Fin.append_left p.1 p.2)
    · exact funext (Fin.append_right p.1 p.2)
  right_inv x := Fin.append_castAdd_natAdd

/-- Tensor two signals by multiplying their values on consecutive segments of one word. -/
private def stitch (v : (Fin m → I) → ℂ) (w : (Fin n → I) → ℂ)
    (x : Fin (m+n) → I) : ℂ := v (front m n x) * w (back m n x)

private theorem pieces (p : Fin m → I) (q : Fin n → I) :
    front m n (join I m n (p,q)) = p ∧ back m n (join I m n (p,q)) = q :=
  ⟨funext (Fin.append_left p q), funext (Fin.append_right p q)⟩

variable [Fintype I] [DecidableEq I]

private theorem entry (m n : ℕ) (A : Matrix I I ℂ) (x y : Fin (m+n) → I) :
    tensor (m+n) A x y =
      tensor m A (front m n x) (front m n y) * tensor n A (back m n x) (back m n y) :=
  Fin.prod_univ_add (fun i : Fin (m+n) => A (x i) (y i))

private theorem stitch_mul (A : Matrix I I ℂ) (v : (Fin m → I) → ℂ)
    (w : (Fin n → I) → ℂ) :
    (tensor (m+n) A).mulVec (stitch v w) =
      stitch ((tensor m A).mulVec v) ((tensor n A).mulVec w) := by
  funext x
  let f (y : Fin (m+n) → I) := tensor (m+n) A x y * stitch v w y
  change (∑ y, f y) = (∑ p, tensor m A (front m n x) p * v p) *
    (∑ q, tensor n A (back m n x) q * w q)
  rw [← Equiv.sum_comp (join I m n) f, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro q _
  dsimp only [f, stitch]
  rw [entry, (pieces p q).1, (pieces p q).2]
  exact mul_mul_mul_comm _ _ _ _

/-- Common tensor eigenspace for the prescribed phase of each twist. -/
@[expose] def sector (B : U → Matrix I I ℂ) (χ : U → ℂ) (r : ℕ) :
    Submodule ℂ ((Fin r → I) → ℂ) where
  carrier := {v | ∀ u, Matrix.toLin' (tensor r (B u)) v = χ u • v}
  zero_mem' := by intro u; rw [map_zero, smul_zero]
  add_mem' := by
    intro v w hv hw u
    rw [map_add, hv u, hw u, smul_add]
  smul_mem' := by
    intro c v hv u
    rw [map_smul, hv u, smul_comm]

/-- Complex dimension of the simultaneous phase eigenspace. -/
@[expose] def mult (B : U → Matrix I I ℂ) (χ : U → ℂ) (r : ℕ) : ℕ :=
  Module.finrank ℂ (sector B χ r)

variable {B : U → Matrix I I ℂ} {χ ψ : U → ℂ}

private theorem stitch_mem (v : sector B χ m) (w : sector B ψ n) :
    stitch v.val w.val ∈ sector B (χ * ψ) (m+n) := by
  intro u
  have hv : (tensor m (B u)).mulVec v.val = χ u • v.val := v.property u
  have hw : (tensor n (B u)).mulVec w.val = ψ u • w.val := w.property u
  change (tensor (m+n) (B u)).mulVec (stitch v.val w.val) = _
  rw [stitch_mul, hv, hw]
  funext x
  exact mul_mul_mul_comm (χ u) (v.val (front m n x)) (ψ u) (w.val (back m n x))

/-- Tensor with a fixed vector to pass to the sector with product character. -/
private def extend (m : ℕ) (χ : U → ℂ) (w : sector B ψ n) :
    sector B χ m →ₗ[ℂ] sector B (χ * ψ) (m+n) where
  toFun v := ⟨stitch v.val w.val, stitch_mem v w⟩
  map_add' v z := by
    apply Subtype.ext
    funext x
    exact add_mul (v.val (front m n x)) (z.val (front m n x)) (w.val (back m n x))
  map_smul' c v := by
    apply Subtype.ext
    funext x
    exact mul_assoc c (v.val (front m n x)) (w.val (back m n x))

theorem extend_le (m : ℕ) (χ : U → ℂ) (w : sector B ψ n) (hw : w ≠ 0) :
    mult B χ m ≤ mult B (χ * ψ) (m+n) := by
  unfold mult
  apply LinearMap.finrank_le_finrank_of_injective (f := extend m χ w)
  have ex : ∃ y, w.val y ≠ 0 := by
    by_contra h
    apply hw
    apply Subtype.ext
    funext y
    exact Classical.byContradiction (fun hn => h ⟨y,hn⟩)
  obtain ⟨y, hy⟩ := ex
  intro v z eq
  apply Subtype.ext
  funext x
  have h : stitch v.val w.val (join I m n (x,y)) =
      stitch z.val w.val (join I m n (x,y)) :=
    congrArg (fun t : sector B (χ * ψ) (m+n) => t.val (join I m n (x,y))) eq
  unfold stitch at h
  rw [(pieces x y).1, (pieces x y).2] at h
  exact mul_right_cancel₀ hy h

private theorem repeat_le (w : sector B χ n) (hw : w ≠ 0) (r k : ℕ) :
    mult B χ r ≤ mult B (χ ^ (k+1)) (r+k*n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ χ (k+1), Nat.succ_mul, ← Nat.add_assoc]
    exact ih.trans (extend_le (r+k*n) (χ ^ (k+1)) w hw)

theorem shift (B : U → Matrix I I ℂ) (χ : U → ℂ) {q : ℕ}
    (hq : 0 < q) (torsion : ∀ u, χ u ^ q = 1) :
    ∃ c : ℕ, ∀ r, mult B χ r ≤ mult B 1 (r+c) := by
  by_cases h : ∃ n, ∃ w : sector B χ n, w ≠ 0
  · obtain ⟨n,w,hw⟩ := h
    refine ⟨(q-1)*n, ?_⟩
    intro r
    have hp : χ ^ (q-1+1) = 1 := by
      rw [Nat.sub_add_cancel hq]
      funext u
      rw [Pi.pow_apply]
      exact torsion u
    have v := repeat_le w hw r (q-1)
    rw [hp] at v
    exact v
  · refine ⟨0, ?_⟩
    intro r
    have van (x : sector B χ r) : x = 0 :=
      Classical.byContradiction (fun hx => h ⟨r,x,hx⟩)
    unfold mult
    apply LinearMap.finrank_le_finrank_of_injective
      (f := (0 : sector B χ r →ₗ[ℂ] sector B 1 (r+0)))
    exact fun x y _ => (van x).trans (van y).symm

end BHP9.Clock
end
