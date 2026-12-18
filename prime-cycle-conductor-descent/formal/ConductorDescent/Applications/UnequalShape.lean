module

public import ConductorDescent.Applications.UnequalTrials
public import ConductorDescent.Applications.TwinSkew

/-!
# A nonzero difference of the two masks

Use the positive and negative supports separately.
Their sizes differ by zero, five or ten, so the
signed mass vanishes in characteristic five.
-/

public section

namespace ConductorDescent.Unequal

open Motion DigitCheck

open Triples
open Progression (Coeffs)

/-- Cardinalities of the two signs after deleting the common sites. -/
@[expose]
def Fits (p q : ℕ) : Prop := 0 < p ∧ q ≤ 5 ∧ (p = q ∨ p = q + 5 ∨ p = q + 10)

/-- Signed difference on the complement of the five-set anchor. -/
structure Difference (A P Q : Part) : Prop where
  first : Disjoint A P
  second : Disjoint A Q
  separate : Disjoint P Q
  fit : Fits P.card Q.card
  skew : ∀ t, Twin.delta (ink A) (ink P - ink Q) t = 0

variable {A P Q : Part} {i l p w a : ℕ}

theorem ink_sum (X : Part) : ∑ i, ink X i = (X.card : ZMod 5) := by
  simp only [ink, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem Difference.mass (h : Difference A P Q) : ∑ i, (ink P - ink Q) i = 0 := by
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, ink_sum]
  rcases h.fit.2.2 with he | he | he <;> rw [he]
  · exact sub_self _
  · rw [Nat.cast_add, ZMod.natCast_self, add_zero, sub_self]
  rw [Nat.cast_add, show ((10 : ℕ) : ZMod 5) = 0 by decide, add_zero, sub_self]

private theorem linear (h : Difference A P Q) (t : ZMod 29) :
    ∑ i, (ink A (i + t) - ink A (i - t)) * (ink P - ink Q) i = 0 := by
  have he (x : Coeffs) (s : ZMod 29) : ∑ i, ink A (i + s) * x i = Twin.corr x (ink A) s :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hx := h.skew t
  rw [Twin.delta] at hx
  simp only [sub_mul, Finset.sum_sub_distrib, sub_eq_add_neg _ t, he, Twin.opposite]
  exact sub_eq_zero.mpr (sub_eq_zero.mp hx).symm

private theorem first_rows (h : Difference (seed (a + p)) P Q) (hp : p < w) (hl : l < 29) :
    score w p 29 (equations a w l) (fun i => (ink P - ink Q) i) = 0 := by
  rw [score]
  apply Finset.sum_eq_zero
  intro i _
  rw [equations, ite_eq_left hl, coeff, at_mark, diagonal a hp]
  by_cases hi : i = l
  · subst i
    by_cases hx : (l : ZMod 29) ∈ seed (a + p)
    · simp only [Pi.sub_apply, ink, Finset.disjoint_left.mp h.first hx,
        Finset.disjoint_left.mp h.second hx, ite_false, sub_self, mul_zero]
    rw [ite_eq_left rfl, ite_eq_right (mt (chunk_site a hp hl).mp hx), zero_mul]
  simp [hi]

theorem Difference.solve (h : Difference (seed (a + p)) P Q) (hp : p < w) :
    Satisfies w p 29 44 (matrix a w) (fun i => (ink P - ink Q) i) := by
  intro l hl
  rw [matrix]
  split
  · by_cases h₁ : l < 29
    · exact first_rows h hp h₁
    let t := l - 29 + 1
    rw [score, OddCatalog.sum_sites]
    apply Eq.trans _ (linear h t)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [equations, ite_eq_right h₁, coeff_collect hp i.val_lt, at_diff,
      chunk_ink a hp, chunk_ink a hp]
    have ht : t ≤ 29 + i.val := by unfold t; omega
    change (_ - ink _ (↑(29 + i.val - t : ℕ))) * _ = _
    rw [Nat.cast_sub ht, Nat.cast_add i.val t, Nat.cast_add 29 i.val,
      ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val]
  rw [score, OddCatalog.sum_sites]
  refine Eq.trans ?_ h.mass
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff, at_mark, mask_bit (field_bound hp i.val_lt), ite_eq_left rfl,
    one_mul, ZMod.natCast_zmod_val]

end ConductorDescent.Unequal
