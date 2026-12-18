module

public import ConductorDescent.NineMotion.Middle.Energy
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The size test and field widths

The largest possible sum of the two scores is 250. Hence
each weighted sum is at most 512000. In the time coordinates
we leave a bias of fifteen for the later subtraction.
-/

public section

namespace ConductorDescent.NineMotion.Middle.Pairs

open Triples Finset

/-- Sum of a row’s difference counts for two masks of sizes a and b. -/
@[expose] def volume (a b : ℕ) : ℤ := (a : ℤ)^2 + b^2 + (a : ℤ)*b

/-- Test the combined size and total weight against catalogue row r. -/
@[expose] def compatible (a c e r : ℕ) : Bool :=
  decide (Catalogue.mass r = (a : ℤ) + 5 + (c + e : ℤ) ∧
    volume a 5 + volume c e = 5 * addUp (Catalogue.coordinate r) 29 +
      29 * (Catalogue.mass r - 15))

variable {i r : ℕ} {d j : Site} {T U V : Mask}

theorem small (hi : i < 183) : (seed i).card = 4 ∨ (seed i).card = 5 :=
  (seed_bounds (by omega : i < 12554)).2.mpr hi

theorem row_total (hi : i < 183) (ht : T.card = 5) :
    ∑ t, score (seed i) T t ≤ 75 := by
  rw [score_total,ht]
  rcases small hi with h|h <;> rw [h] <;> decide

theorem first_range (hi : i < 183) (hj : j ≠ 0) :
    0 ≤ energy (alone (seed i)) j ∧ energy (alone (seed i)) j ≤ 51200 := by
  have he : score (seed i) ∅ = alone (seed i) := by
    ext t
    simp [score,alone,differenceCount,differenceFibre]
  rw [← he]
  refine ⟨row_test hj _ _,?_⟩
  apply le_trans (score_bound _ _ _)
  rcases small hi with h|h <;> rw [h,card_empty] <;> decide

namespace Match

variable (h : Match i r d T U V)
include h

theorem layout : compatible (count i) U.card V.card r = true := by
  have he := sum_congr (s₁ := univ) rfl fun t _ => h.value t
  have hm : Catalogue.mass r = ((seed i).card : ℤ) + T.card + (U.card + V.card : ℤ) := h.size_eq
  have hn : (univ : Mask).card = 29 := by decide
  have hx : addUp (Catalogue.coordinate r) 29 = ∑ t, Catalogue.model r t := by
    rw [← addUp_sites,addUp_sum,addUp_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [Catalogue.model,ZMod.val_natCast_of_lt (mem_range.mp hk)]
  unfold rotate at he
  rw [sum_add_distrib,← mul_sum,sum_const,hn,nsmul_eq_mul,Nat.cast_ofNat,
    sum_add_distrib,score_total,score_total,change h.nonzero,size_seed h.seed_lt,
    h.five,Nat.cast_ofNat] at he
  rw [size_seed h.seed_lt,h.five,Nat.cast_ofNat] at hm
  rw [compatible,decide_eq_true_eq,hx]
  exact ⟨hm,he.symm⟩

theorem pooled_range (t : Site) : 0 ≤ pooled r d t ∧ pooled r d t < 64 := by
  have := small h.seed_lt
  have := h.five
  have hh := h.other
  unfold allowed at hh
  have := score_range (seed i) T t
  have := score_range U V t
  rw [h.time]
  omega

theorem limits (hj : j ≠ 0) :
    0 ≤ energy (pooled r d) j ∧ energy (pooled r d) j ≤ 512000 := by
  have hu : ∑ t, score U V t ≤ 175 := by
    have hh := h.other
    rw [score_total]
    rcases hh with ⟨hc|hc,he|he|⟨_,he⟩⟩ <;> rw [hc,he] <;> decide
  rw [h.split_energy hj]
  refine ⟨add_nonneg (row_test hj _ _) (row_test hj _ _),?_⟩
  have := row_total h.seed_lt h.five
  have hb := energy_bound (fun t => (score_range (seed i) T t).1) j
  have hc := energy_bound (fun t => (score_range U V t).1) j
  unfold energy at *
  omega

end Match

end ConductorDescent.NineMotion.Middle.Pairs
