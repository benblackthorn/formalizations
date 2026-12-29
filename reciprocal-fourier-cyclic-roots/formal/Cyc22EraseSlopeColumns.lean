module

public import Cyc22EraseSlopeFix
public import Mathlib.Data.Fintype.Sum

public section

/- Standard coefficient-derivative API, left explicit. It has no
   q, direction, marked mask, equations or determinant input. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
open scoped BigOperators Classical

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}

/-- Family of coordinate derivations with the specified action on the variables. -/
structure Partials where
  /-- Polynomial partial derivative indexed by a chart slot. -/
  dx : Slot → Poly →ₗ[ℂ] Poly
  product : ∀ i x y, dx i (x*y) = dx i x*y+x*dx i y
  slot : ∀ i j, dx i (varAt j) = if i = j then 1 else 0

/-- Slot corresponding to each nonbase column of the trimmed system. -/
@[expose] def col : Tag → Slot
  | .inl _ => .radial
  | .inr (.inl i) => .time i
  | .inr (.inr (.inl i)) => .first i
  | .inr (.inr (.inr j)) => .second j

theorem not_base (i : Tag) : col i ≠ .base := by
  rcases i with _ | (i | (i | j)) <;> simp [col]

theorem col_inj : Function.Injective col := by
  intro i j
  rcases i with ⟨⟩ | (i | (i | i)) <;>
    rcases j with ⟨⟩ | (j | (j | j)) <;> simp [col]

namespace Partials

variable (p : Partials)

/-- Combination of the base partial and all nonbase partial derivatives. -/
@[expose] def blend (s : Poly) (z : Tag → Poly) : Poly →ₗ[ℂ] Poly where
  toFun f := s*p.dx .base f + ∑ i, z i*p.dx (col i) f
  map_add' f g := by
    simp only [map_add,mul_add,Finset.sum_add_distrib]
    ring
  map_smul' a f := by
    change s*p.dx .base (a • f) + (∑ i, z i*p.dx (col i) (a • f)) =
      a • (s*p.dx .base f + ∑ i, z i*p.dx (col i) f)
    simp only [map_smul]
    simp only [Algebra.smul_def,mul_add,Finset.mul_sum]
    refine congrArg₂ (· + ·) (mul_left_comm _ _ _) (Finset.sum_congr rfl ?_)
    intro i _
    exact mul_left_comm _ _ _

theorem applied (s : Poly) (z : Tag → Poly) (f : Poly) :
    p.blend s z f = s*p.dx .base f + ∑ i, z i*p.dx (col i) f := rfl

theorem law (s : Poly) (z : Tag → Poly) (x y : Poly) :
    p.blend s z (x*y) = p.blend s z x*y + x*p.blend s z y := by
  have e : (∑ i, z i*p.dx (col i) (x*y)) =
      (∑ i, z i*p.dx (col i) x)*y + x*(∑ i, z i*p.dx (col i) y) := by
    rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [p.product]
    ring
  rw [applied,applied,applied,e,p.product]
  ring

theorem read_base (s : Poly) (z : Tag → Poly) : p.blend s z vs = s := by
  have h : (∑ i, z i*p.dx (col i) vs) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [vs,p.slot,ite_eq_right (not_base i),mul_zero]
  rw [applied,h,add_zero,vs,p.slot,ite_eq_left rfl,mul_one]

theorem read_column (s : Poly) (z : Tag → Poly) (j : Tag) :
    p.blend s z (varAt (col j)) = z j := by
  have h (i : Tag) (n : i ≠ j) : z i*p.dx (col i) (varAt (col j)) = 0 := by
    rw [p.slot,ite_eq_right (fun he => n (col_inj he)),mul_zero]
  rw [applied,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)
    (fun i _ n => h i n),p.slot,ite_eq_right (Ne.symm (not_base j)),mul_zero,
    zero_add,p.slot,ite_eq_left rfl,mul_one]

variable (c : Choice q k h w)

/-- Point derivation obtained by evaluating the weighted partial derivatives. -/
@[expose] def probeAt (s : Poly) (z : Tag → Poly)
    (zero : ∀ i, pt q h w (p.blend s z (trimmed c i)) = 0) : Probe c where
  d := (pt q h w).toLinearMap.comp (p.blend s z)
  product x y := by
    change pt q h w (p.blend s z (x*y)) = pt q h w x*pt q h w (p.blend s z y) +
      pt q h w y*pt q h w (p.blend s z x)
    rw [p.law,map_add,map_mul,map_mul]
    ring
  kills := zero

/- Rows are variable indices, columns equations: this is Jᵀ.
   The next two leaves use precisely this orientation. -/
/-- Matrix of nonbase derivatives of the trimmed equations. -/
@[expose] def table : Matrix Tag Tag Poly :=
  Matrix.of fun i j => p.dx (col i) (trimmed c j)

/-- Base derivatives of the trimmed equations. -/
@[expose] def baseColumn (i : Tag) := p.dx .base (trimmed c i)

/-- Nonbase derivative matrix evaluated at the marked point. -/
abbrev atTable : Matrix Tag Tag ℂ := (pt q h w).mapMatrix (p.table c)

theorem at_entry (i j : Tag) :
    p.atTable c i j = pt q h w (p.dx (col i) (trimmed c j)) := rfl

end Partials

end Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
end
