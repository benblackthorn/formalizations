module

public import ConductorDescent.Interval.Peak.Signs
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Positivity

/-!
# The two by two system of kernels as a single positive matrix
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Full

open Matrix
open scoped ComplexOrder

/-- The normalized matrix entries, indexed by the two blocks and
by the lag within each block. -/
@[expose]
noncomputable def kernel (S : Bool → Side p G) (i j : Bool) (t : G) : ℝ :=
  2/p * ((S i).entry (S j) t : ℝ) - 1

/-- Real entries viewed in the complex numbers for the spectral step. -/
@[expose]
noncomputable def block (k : Bool → Bool → G → ℝ) : Matrix (Bool × G) (Bool × G) ℂ :=
  Matrix.of fun x y => k x.1 y.1 (x.2⁻¹*y.2)

variable (S : Bool → Side p G)

private noncomputable def base : Matrix (Bool × G) (Bool × G) ℂ :=
  Matrix.of fun x y => ((4 * (S y.1).test y.2 x - 1 : ℝ) : ℂ)

private theorem gram (lo : 0 < p) (n : Fintype.card G = 4*p-1) :
    (8*(p:ℝ)) • block (kernel S) =
      (base S)ᴴ * base S + (2:ℝ) • Matrix.vecMulVec (1 : Bool × G → ℂ) (star 1) := by
  apply Matrix.ext
  intro x y
  have e := Side.shifts (S x.1) (S y.1) n lo x.2 y.2
  symm
  simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.vecMulVec_apply,
    base,of_apply,Pi.one_apply,star_one,mul_one,Complex.real_smul,Complex.star_def,
    Complex.conj_ofReal,block,kernel]
  exact_mod_cast e

theorem positive (lo : 0 < p) (n : Fintype.card G = 4*p-1) :
    (block (kernel S)).PosSemidef := by
  have h := (posSemidef_conjTranspose_mul_self (base S)).add
    ((posSemidef_vecMulVec_self_star (1 : Bool × G → ℂ)).smul (by norm_num : (0:ℝ) ≤ 2))
  rw [← gram S lo n] at h
  have hpos : 0 < 8*(p:ℝ) := by positivity
  have t := h.smul (inv_nonneg.mpr hpos.le)
  rwa [inv_smul_smul₀ hpos.ne'] at t

end Full

end ConductorDescent.Interval.Peak
