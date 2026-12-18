module

public import ConductorDescent.Basic.BitColumns
public import ConductorDescent.Applications.TwinSqueeze
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Reading both groups of signs

Reverse each of the two lists of selected sites. Both
parts of the sum then reindex by their original sites.
-/

public section

namespace ConductorDescent.Unequal

open Motion DigitCheck

open Triples
open Twin (Signs active_mem active_size selected)
open Progression (Coeffs)

/-- Site of a field of the compressed vector. -/
@[expose]
def site (s : ℕ → ℕ) (p n j : ℕ) : ℕ := Solo.pos (maskColumn s p) (n - 1 - j) 29

/-- The two groups of signs followed by the known coordinate one. -/
@[expose]
def vector (f g : ℕ → ℕ) (p n : ℕ) (u v : Coeffs) (j : ℕ) : ZMod 5 :=
  if j < 19 then v (site f p 19 j) else if j < 19 + n then u (site g p n (j - 19)) else 1

variable {p n j w : ℕ} {s f g : ℕ → ℕ} {u v : Coeffs}

theorem site_lt (h : (read s p).card = n) (hj : j < n) : site s p n j < 29 :=
  Solo.site_lt (by rw [active_size, h]; omega)

private theorem site_in (h : (read s p).card = n) (hj : j < n) :
    (site s p n j : ZMod 29) ∈ read s p := by
  apply (active_mem _ _ (site_lt h hj)).mp
  exact selected _ (by rw [active_size, h]; omega)

theorem sign (hf : (read f p).card = 19) (hg : (read g p).card = n)
    (hu : Signs (read g p) u) (hv : Signs (read f p) v) (j : ℕ) :
    vector f g p n u v j = 1 ∨ vector f g p n u v j = -1 := by
  rw [vector]
  split
  · exact hv.sign _ (site_in hf (by assumption))
  split
  · exact hu.sign _ (site_in hg (by omega))
  exact .inl rfl

theorem last (f g : ℕ → ℕ) (p n : ℕ) (u v : Coeffs) : vector f g p n u v (19 + n) = 1 := by
  simp [vector]

private theorem restricted (h : (read s p).card = n) (hu : Signs (read s p) u) (x : Coeffs) :
    ∑ j ∈ Finset.range n, x (site s p n j) * u (site s p n j) = ∑ i, x i * u i := by
  let a (i : ℕ) := x i * u i
  change ∑ j ∈ Finset.range n, a (Solo.pos (maskColumn s p) (n - 1 - j) 29) = _
  rw [Finset.sum_range_reflect (fun j => a (Solo.pos (maskColumn s p) j 29)), ← h,
    ← active_size, ← Solo.selected_sum, OddCatalog.sum_sites]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [a]
  rw [ZMod.natCast_zmod_val]
  split
  · rfl
  rename_i hi
  have hh := active_mem s p i.val_lt
  rw [ZMod.natCast_zmod_val] at hh
  rw [hu.outside _ (mt hh.mpr hi), mul_zero]

theorem row_value (hf : (read f p).card = 19) (hg : (read g p).card = n)
    (hu : Signs (read g p) u) (hv : Signs (read f p) v) (z : Lanes) (x y : Coeffs)
    (hx : ∀ j < 19, coeff w p j z = x (site f p 19 j))
    (hy : ∀ j < n, coeff w p (19 + j) z = y (site g p n j)) :
    score w p (19 + n + 1) z (vector f g p n u v) =
      (∑ i, x i * v i) + (∑ i, y i * u i) + coeff w p (19 + n) z := by
  rw [score, Finset.sum_range_succ, last, mul_one, Finset.sum_range_add,
    ← restricted hf hv x, ← restricted hg hu y]
  refine congrArg (· + _) (congrArg₂ (· + ·) ?_ ?_)
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [hx j hj', vector, ite_eq_left hj']
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  rw [hy j hj', vector, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

end ConductorDescent.Unequal
