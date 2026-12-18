module

public import ConductorDescent.Basic.BitColumns
public import ConductorDescent.Applications.TwinSqueeze
import Mathlib.Algebra.BigOperators.Intervals

/-!
# The sign vector of length eleven

Reverse the order of the selected sites and append one.
This turns the trace equation into a homogeneous equation.
-/

public section

namespace ConductorDescent.Twin

open Progression (Coeffs)

open Motion DigitCheck

open Triples

/-- Ten signs read backwards, followed by the constant coordinate. -/
@[expose]
def vector (M : ℕ → Bool) (u : Coeffs) (j : ℕ) : ZMod 5 :=
  if j = 10 then 1 else u (Solo.pos M (10 - 1 - j) 29)

variable {w p o m j : ℕ} {l : ℕ → ℕ} {u : Coeffs}

theorem vector_sign (h : Signs (read l p) u) (hl : (read l p).card = 10) (hj : j < 11) :
    vector (maskColumn l p) u j = 1 ∨ vector (maskColumn l p) u j = -1 := by
  rw [vector]
  split
  · exact Or.inl rfl
  have hi : 10 - 1 - j < Solo.count (maskColumn l p) 29 := by rw [active_size, hl]; omega
  exact h.sign _ ((active_mem _ _ (Solo.site_lt hi)).mp (selected _ hi))

theorem row_value (h : Signs (read l p) u) (hl : (read l p).card = 10)
    (hp : p < w) (ho : o < m) (f : ℕ → Lanes) (b : Lanes) :
    score (w * m) (o * w + p) 11
      (extraField (w * m)
        (squeeze (w * m) (fun i => repeatBits w (m * 10) (l i)) f 29) b)
      (vector (maskColumn l p) u) =
      (∑ i : ZMod 29, coeff w p o (f i.val) * u i) + b.atBit (o * w + p) := by
  have he := (active_size l p).trans hl
  have hq := field_bound hp ho
  have hb : vector (maskColumn l p) u 10 = 1 := ite_eq_left rfl
  rw [score, Finset.sum_range_succ, appended hq, hb, mul_one]
  refine congrArg (· + _) ?_
  let g (i : ℕ) := coeff w p o (f i) * u i
  calc
    _ = ∑ j ∈ Finset.range 10, g (Solo.pos (maskColumn l p) (10 - 1 - j) 29) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [original hq hj', squeeze_coeff hp ho hj' (by rwa [he]), he, vector,
        ite_eq_right hj'.ne]
    _ = _ := by
      rw [Finset.sum_range_reflect (fun j => g (Solo.pos (maskColumn l p) j 29)), ← he,
        ← Solo.selected_sum, OddCatalog.sum_sites]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [g]
      rw [ZMod.natCast_zmod_val]
      split
      · rfl
      rename_i hi
      have hh := active_mem l p i.val_lt
      rw [ZMod.natCast_zmod_val] at hh
      rw [h.outside _ (mt hh.mpr hi), mul_zero]

end ConductorDescent.Twin
