module

public import ConductorDescent.Support.Nineteen.RectangleBudget
import ConductorDescent.Support.Nineteen.SignTypes
import ConductorDescent.Support.Nineteen.MixedBlocks
import ConductorDescent.Boundary.Splitting

/-!
# The rectangle costs and the strict budget at five by thirteen
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary
open scoped Classical

namespace Order19

open Finset
open Interval.Nineteen (Pair Division)

variable {k q s : ℕ} {A B : Row} {R : Lags} {S T : Finset Time}

theorem shared_letter (pair : Pair k A B) (lags : InverseLags k A B R)
    (dis : Disjoint S T) (meet : ¬ Disjoint (S.image A) (T.image A)) :
    totalNonbase R + 36 < ∑ t, (R t).length := by
  obtain ⟨z,hz,hz'⟩ := not_disjoint_iff.mp meet
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨y,hy,same⟩ := mem_image.mp hz'
  let t := x⁻¹ * y
  have ne : t ≠ 1 := fun eq =>
    disjoint_left.mp dis hx ((inv_mul_eq_one.mp eq).symm ▸ hy)
  have hit : 1 ∈ products t A := by
    refine Multiset.mem_map.mpr ⟨x,mem_univ_val x,?_⟩
    change A x * star (A (x * t)) = 1
    rw [show x * t = y from mul_inv_cancel_left x y,same,
      star_eq_inv pair.hk (pair.row x),mul_inv_cancel₀ (letter_ne_zero pair.hk (pair.row x))]
  have m := Multiset.one_le_count_iff_mem.mpr hit
  have e := reserve pair.hk (lags.2.1 t ne)
  rw [corrections] at e
  have h := sum_lt_sum (fun u hu => correction_size pair lags
    (show u ≠ 1 from (mem_erase.mp (show u ∈ offlags from hu)).1))
    (show ∃ u ∈ offlags, nonbase (R u) + 2 < (R u).length from
      ⟨t,mem_erase.mpr ⟨ne,mem_univ t⟩,by omega⟩)
  rw [sum_add_distrib,sum_const,offlags_card,← nonbase_sum lags,← length_sum lags] at h
  exact h

theorem rectangle_minimum (pair : Pair k A B) (lags : InverseLags k A B R)
    (P : Division k q s A) :
    (q = 7 → 60 ≤ totalNonbase R) ∧
    (q = 5 → 48 ≤ totalNonbase R ∧ 48 + 36 < ∑ t, (R t).length) := by
  have shape := P.shape
  unfold Interval.Nineteen.Mixed at shape
  have n := P.size
  have a := P.small
  have b := P.large
  have c := P.total
  have full := P.full
  have short : CycleBlock A q P.S := ⟨card_pos.mp (by omega),P.short⟩
  have tall : CycleBlock A s P.T := ⟨card_pos.mp (by omega),P.long⟩
  obtain ⟨_,_,dq,ds,_⟩ := P.form.form
  obtain ⟨low,away,_⟩ := rectangle_budget pair lags P.form.left P.form.right P.ne dq ds
    P.dis short tall
  constructor
  · intro seven
    refine le_trans ?_ low
    rcases le_or_gt 7 P.S.card with big | small
    · exact le_trans (by decide : 60 ≤ 6 * 10)
        (Nat.mul_le_mul (by omega) (by omega))
    exact le_trans (by decide : 60 ≤ 5 * 12)
      (Nat.mul_le_mul (by omega) (by omega))
  intro five
  obtain ⟨f,g⟩ := full (by omega)
  have h : s = 13 := by omega
  rw [f.trans five,g.trans h] at low away
  refine ⟨low,?_⟩
  by_cases d : Disjoint (P.S.image A) (P.T.image A)
  · have u := away d (by decide) (by decide)
    have := lower_sum pair lags
    omega
  have := shared_letter pair lags P.dis d
  omega

end Order19

/-- Bounds at one lag and the one-direction rectangle costs in types X, Y and Z.
For Y even the capacity obtained by reserving only the 36 corrections exceeds 48. -/
theorem mixed_rectangle_costs_at_nineteen :
  ∀ (k : ℕ), Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    ∀ q s, Mixed k q s A → ∀ R, InverseLags k A B R →
    (∀ t : Time, t ≠ 1 → nonbase (R t) ≤ 4 ∧
      (2 ≤ number s (R t) → nonbase (R t) ≤ 2)) ∧
    (q = 7 → 60 ≤ totalNonbase R) ∧
    (q = 5 → 48 ≤ totalNonbase R ∧ 48 + 36 < ∑ t, (R t).length) := by
  intro k ho least A B h q s mixed R lags
  have pair : Interval.Nineteen.Pair k A B := ⟨ho,least,size_time,h⟩
  obtain ⟨P⟩ := mixed.divide pair
  refine ⟨?_,rectangle_minimum pair lags P⟩
  intro t ne
  obtain ⟨_,_,length,extra⟩ := lags.caps pair mixed ne
  have := correction_size pair lags ne
  omega

theorem mixed_rectangle_costs_at_nineteen_statement : MixedRectangleCostsAtNineteen :=
  mixed_rectangle_costs_at_nineteen

end ConductorDescent.Statements
