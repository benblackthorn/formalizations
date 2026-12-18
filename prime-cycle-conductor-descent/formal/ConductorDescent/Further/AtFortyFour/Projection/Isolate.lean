module

public import ConductorDescent.Further.AtFortyFour.Projection.Bundle

/-!
# One product at a given difference

Take either every fibre lag or only the lags inside a pair.
A unique ordered pair of cells then gives a product of two
nonzero Fourier coefficients.
-/

public section

namespace ConductorDescent.FortyFour

namespace Lift

open Finset

/-- One moving exponent modulo nine at the chosen origin in each fibre. -/
abbrev Heights := I → Nine

/-- The fibre with index `c` together with its translate by `t`, a singleton when `t` is zero. -/
@[expose]
def pool (k : Bool) (t c : I) : Finset I := {c, plus k c t}

/-- The residue is zero or equals one of the moving exponents in this fibre’s pool. -/
@[expose]
def possible (k : Bool) (t : I) (a : Heights) (c : I) (b : Nine) : Prop :=
  b = 0 ∨ b = a c ∨ b = a (plus k c t)

instance (k : Bool) (t : I) (a : Heights) (c : I) (b : Nine) :
    Decidable (possible k t a c b) := by unfold possible; infer_instance

/-- Among possible cell pairs at difference `s`, the selected pairs are exactly those
from pools `x` and `y` with starting residue `r`. The flag selects all pairs or just those
within one pool. -/
@[expose]
def only (k : Bool) (t : I) (a : Heights) (x y : I) (r s : Nine) (all : Bool) : Prop :=
  ∀ (c e : I) (b : Nine), possible k t a c b → possible k t a e (b-s) →
    (all = true ∨ e ∈ pool k t c ↔ c ∈ pool k t x ∧ e ∈ pool k t y ∧ b = r)

instance (k : Bool) (t : I) (a : Heights) (x y : I) (r s : Nine) (all : Bool) :
    Decidable (only k t a x y r s all) := by unfold only; infer_instance

variable {G : Type*} [Fintype G] [CommGroup G] {k all : Bool} {n : ℕ}

private def forward (k : Bool) (c : I) : I ≃ I where
  toFun := plus k c
  invFun e := if k then e-c else e ^^^ c
  left_inv := by intro d; revert k c d; decide +kernel
  right_inv := by intro d; revert k c d; decide +kernel

variable {H : Higher 3 n G} {f : Chart k G} {s : Nine} {t : I} {a : Heights}

private theorem identity (H : Higher 3 n G) (f : Chart k G) (all : Bool) (t : I)
    (hm : 9 ∣ 3^(n+1)) (hs : Active 3 s) :
    ∑ c, ∑ e, ∑ b, (if all = true ∨ e ∈ pool k t c then
      block H f c b * star (block H f e (b-s)) else 0) = 0 := by
  have shift : ∀ (l : Bool) (u i d : I), plus l i d ∈ pool l u i ↔ d = 0 ∨ d = u := by
    decide +kernel
  have move (c : I) : (∑ e, ∑ b, (if all = true ∨ e ∈ pool k t c then
      block H f c b * star (block H f e (b-s)) else 0)) =
      ∑ d, (if all = true ∨ d = 0 ∨ d = t then
        ∑ b, block H f c b * star (block H f (plus k c d) (b-s)) else 0) := by
    rw [← Equiv.sum_comp (forward k c)]
    apply sum_congr rfl
    intro d _
    simp only [forward, Equiv.coe_fn_mk, shift, ← ite_sum_zero]
  simp_rw [move]
  rw [sum_comm]
  apply sum_eq_zero
  intro d _
  rw [← ite_sum_zero, block_identity H f s hm hs d, ite_self]

theorem separate {x y : I} {r : Nine}
    (hm : 9 ∣ 3^(n+1)) (hs : Active 3 s)
    (cover : ∀ c j, possible k t a c (code H f c j))
    (isolated : only k t a x y r s all)
    (left : ∑ c ∈ pool k t x, block H f c r ≠ 0)
    (right : ∑ e ∈ pool k t y, block H f e (r-s) ≠ 0) : False := by
  apply mul_ne_zero left (star_ne_zero.mpr right)
  rw [star_sum, sum_mul]
  refine Eq.trans ?_ (identity H f all t hm hs)
  let Q (c e : I) (b : Nine) := block H f c b * star (block H f e (b-s))
  trans ∑ c, ∑ e, ∑ b, if c ∈ pool k t x ∧ e ∈ pool k t y ∧ b = r then Q c e b else 0
  · simp only [ite_and, ← ite_sum_zero, sum_ite_eq', mem_univ, ite_true, sum_ite_mem_eq]
    simp only [Q, mul_sum]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro b _
  by_cases h : possible k t a c b
  · by_cases u : possible k t a e (b-s)
    · exact if_congr (isolated c e b h u).symm rfl rfl
    have zero : block H f e (b-s) = 0 := block_vanish fun j eq => u (eq ▸ cover e j)
    simp [Q, zero]
  have zero : block H f c b = 0 := block_vanish fun j eq => h (eq ▸ cover c j)
  simp [Q, zero]

end Lift

end ConductorDescent.FortyFour
