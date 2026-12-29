module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.LinearCombination

public section

noncomputable section

namespace BHP6.Dita.Skew

/-- Ten coordinates for skew entries away from the origin. -/
inductive Coord
  | a | b | u | v | d | e | l | m | n | r

/-- The fifteen unordered row pairs grouped by their paired endpoints. -/
inductive Edge
  | Uo (p : Bool)
  | Vo (q : Bool)
  | so | uu | vv
  | Us (p : Bool)
  | Vs (q : Bool)
  | UV (p q : Bool)

variable {K : Type} [Field K]

/-- Sign convention assigning one to false and minus one to true. -/
@[expose] def sign (K : Type) [Field K] (p : Bool) : K := if p then -1 else 1

/-- Edge equation on the skew coordinates with coefficient `g`. -/
@[expose] def effect (g : K) (x : Coord → K) : Edge → K
  | .Uo p => x .a + sign K p * (x .u - x .d) - 2*g*(x .r + sign K p * x .n)
  | .Vo q => -x .b + sign K q * (x .e - x .v) + 2*g*(x .r + sign K q * x .m)
  | .so => -2*x .a + 2*x .b
  | .uu => -2*x .u + 4*x .m
  | .vv => 2*x .v + 4*x .n
  | .Us p => -x .a + sign K p * (x .u - x .d) +
      2*g*(x .r + sign K p * (x .n + x .v))
  | .Vs q => x .b + sign K q * (x .e - x .v) +
      2*g*(-x .r + sign K q * (x .u - x .m))
  | .UV p q => sign K p * (x .d - 2*x .m) + sign K q * (x .e + 2*x .n) +
      g*(sign K p * sign K q * (x .a - x .b) + sign K q * x .u - sign K p * x .v)

/-- Linear map collecting the skew equations for all fifteen row pairs. -/
@[expose] def equations (g : K) : (Coord → K) →ₗ[K] (Edge → K) where
  toFun := effect g
  map_add' := by
    intro x y
    funext j
    cases j <;> simp only [effect, Pi.add_apply] <;> ring
  map_smul' := by
    intro t x
    funext j
    cases j <;> simp only [effect, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] <;> ring

/-- Complete four free parameters to the ten skew coordinates. -/
@[expose] def assemble (g : K) (z : Fin 4 → K) : Coord → K
  | .a => 2*g*z 3
  | .b => 2*g*z 3
  | .u => 2*z 1
  | .v => -2*z 2
  | .d => 2*z 1 - 2*g*z 2
  | .e => -2*z 2 - 2*g*z 1
  | .l => z 0
  | .m => z 1
  | .n => z 2
  | .r => z 3

/-- Retain the last four coordinates in the prescribed order. -/
@[expose] def choose (x : Coord → K) : Fin 4 → K := ![x .l, x .m, x .n, x .r]

theorem enters (g : K) (z : Fin 4 → K) : assemble g z ∈ LinearMap.ker (equations g) := by
  change effect g (assemble g z) = 0
  funext j
  cases j <;> simp only [effect, assemble, Pi.zero_apply] <;> ring

variable [CharZero K]

theorem recover (g : K) (x : Coord → K) (h : x ∈ LinearMap.ker (equations g)) :
    assemble g (choose x) = x := by
  change effect g x = 0 at h
  have atEdge (j : Edge) : effect g x j = 0 := congrFun h j
  have up := atEdge (.Uo false)
  have un := atEdge (.Uo true)
  have vp := atEdge (.Vo false)
  have vn := atEdge (.Vo true)
  have uu := atEdge .uu
  have vv := atEdge .vv
  have plus : sign K false = 1 := rfl
  have minus : sign K true = -1 := rfl
  simp only [effect, plus, minus] at up un vp vn uu vv
  have nz : (2 : K) ≠ 0 := by norm_num
  funext j
  cases j
  · change 2*g*x .r = x .a
    apply mul_left_cancel₀ nz
    linear_combination (-1 : K) * up - un
  · change 2*g*x .r = x .b
    apply mul_left_cancel₀ nz
    linear_combination vp + vn
  · change 2*x .m = x .u
    apply mul_left_cancel₀ nz
    linear_combination uu
  · change -2*x .n = x .v
    apply mul_left_cancel₀ nz
    linear_combination (-1 : K) * vv
  · change 2*x .m - 2*g*x .n = x .d
    apply mul_left_cancel₀ nz
    linear_combination up - un + uu
  · change -2*x .n - 2*g*x .m = x .e
    apply mul_left_cancel₀ nz
    linear_combination (-1 : K) * vp + vn - vv
  · rfl
  · rfl
  · rfl
  · rfl

end BHP6.Dita.Skew
