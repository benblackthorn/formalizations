module

public import ConductorDescent.Interval.Peak.Centered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Completing the Gram matrix for unequal columns
-/

public section

namespace ConductorDescent.Interval.Peak

open Finset
open scoped Classical

universe u

variable {G : Type u} [Group G] [Fintype G] {p : ℕ}

namespace Uneven

open Matrix Full
open scoped ComplexOrder

variable (X Y : Column G)

/-- The column indexed by true is X and the other is Y. -/
@[expose] def side (i : Bool) := if i then X else Y

/-- The signs of X and Y in the Gram matrix are 1 and −1, respectively. -/
@[expose] def sign (i : Bool) : ℝ := if i then 1 else -1

/-- Completed Gram entry for two column indices and their relative lag. -/
@[expose] noncomputable def kern (p : ℕ) (i j : Bool) (t : G) : ℝ :=
  (2:ℝ)/p * (sign i * sign j * inner (side X Y i) (side X Y j) t) +
    2/(2*(p:ℝ)-1) * (if i && j then ((if t = 1 then 1 else 0) - 1 / order G) else 0)
    + 1 / order G

private noncomputable def masks : Matrix (Bool × G) (Bool × G) ℂ :=
  of fun z x => ((sign x.1 * test (side X Y x.1) x.2 z : ℝ) : ℂ)

private noncomputable def unit : Matrix G (Bool × G) ℂ :=
  of fun g x => ((if x.1 then centered {1} x.2 g else 0 : ℝ) : ℂ)

private theorem masks_gram (x y : Bool × G) :
    ((masks X Y)ᴴ * masks X Y) x y =
      ((sign x.1 * sign y.1 * inner (side X Y x.1) (side X Y y.1) (x.2⁻¹*y.2) : ℝ) : ℂ) := by
  rw [← test_dot,mul_sum]
  simp only [Matrix.mul_apply,conjTranspose_apply,masks,of_apply,Complex.star_def,
    Complex.conj_ofReal,Complex.ofReal_sum]
  apply sum_congr rfl
  intro z _
  push_cast
  ring

private theorem unit_gram (x y : Bool × G) :
    ((unit (G := G))ᴴ * unit (G := G)) x y =
      ((if x.1 && y.1 then ((if x.2⁻¹*y.2 = 1 then 1 else 0) - 1 / order G)
        else 0 : ℝ) : ℂ) := by
  rcases x with ⟨i,g⟩
  rcases y with ⟨j,h⟩
  cases i <;> cases j <;>
    simp [Matrix.mul_apply,unit,← Complex.ofReal_mul,← Complex.ofReal_sum,center_one]

private theorem gram :
    block (kern X Y p) =
      ((2:ℝ)/p) • ((masks X Y)ᴴ * masks X Y) +
      ((2:ℝ)/(2*(p:ℝ)-1)) • ((unit (G := G))ᴴ * unit) +
      ((1:ℝ)/order G) • vecMulVec (1 : Bool × G → ℂ) (star 1) := by
  apply Matrix.ext
  intro x y
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,
    Pi.one_apply,star_one,mul_one,Complex.real_smul,masks_gram,unit_gram,block,of_apply,kern]
  push_cast
  ring

theorem positive (hp : 0 < p) : (block (kern X Y p)).PosSemidef := by
  rw [gram]
  have pos : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  refine PosSemidef.add (PosSemidef.add
    ((posSemidef_conjTranspose_mul_self _).smul ?_)
    ((posSemidef_conjTranspose_mul_self _).smul ?_))
      ((posSemidef_vecMulVec_self_star _).smul ?_)
  · positivity
  · exact div_nonneg (by norm_num) (by linarith)
  unfold order
  positivity

end Uneven

end ConductorDescent.Interval.Peak
