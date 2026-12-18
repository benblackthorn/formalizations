module

public import ConductorDescent.Statements.HeightData
import ConductorDescent.Interval.PrimeCounts
import ConductorDescent.Interval.Laurent
import ConductorDescent.Interval.Test

/-!
# Uniform counts at individual height differences

The lag test has a converse for every prime-alphabet normalized pair,
without any classification of the heights. For arbitrary rows the same divisibility
holds for selections that omit the zero difference.
-/

public section

namespace ConductorDescent.Interval

universe u

open Finset

variable {p : ℕ} {I : Type u} {W : I → ℂ}

/-- The prime count identity on an arbitrary selection of occurrences. -/
theorem selected_prime_count (pp : p.Prime) (hw : IsRow p W)
    (S : Finset I) (hs : ∑ i ∈ S, W i = 0) {z : ℂ} (hz : z ∈ roots p) :
    (S.filter (fun i => W i = z)).card * p = S.card := by
  let V : ↥S → ℂ := fun i => W i
  have sum : rowSum V = 0 := (sum_subtype S (p := fun i => i ∈ S)
    (fun _ => Iff.rfl) W).symm.trans hs
  have occ : occurrences V z = (S.filter (fun i => W i = z)).card := by
    rw [occurrences, card_filter, card_filter]
    exact (sum_subtype S (p := fun i => i ∈ S) (fun _ => Iff.rfl)
      (fun i => if W i = z then 1 else 0)).symm
  simpa only [occ, Fintype.card_coe] using prime_count pp (W := V)
    (fun i => hw i) sum hz

variable {G : Type u} [Group G] [Fintype G]
  {P : OrderedRows G} {U : SiteHeights G} {t : G}

/-- For arbitrary rows, any union of nonzero differences has sum zero
at every nonidentity lag of a motion. -/
theorem selected_lag_sum (pres : PreservesPooledLags P U) (ht : t ≠ 1)
    (φ : ℤ → Prop) [DecidablePred φ] (skip : ¬ φ 0) :
    ∑ i with φ (heightDifference U t i), correctedList P.1 P.2 t i = 0 := by
  have h := regroup_nonzero (preserves_nonzero.mp pres t ht)
    (fun i => if φ (heightDifference U t i) then 1 else 0)
    (fun _ _ he => by simp only [he]) (fun _ he => by simp only [he, ite_eq_right skip])
  simpa only [mul_ite, mul_one, mul_zero, ← sum_filter] using h

/-- Every such union has cardinality divisible by the prime. -/
theorem selected_lag_dvd (pp : p.Prime) (ha : IsRow p P.1) (hb : IsRow p P.2)
    (pres : PreservesPooledLags P U) (ht : t ≠ 1) (φ : ℤ → Prop) [DecidablePred φ]
    (skip : ¬ φ 0) : p ∣ (univ.filter (fun i => φ (heightDifference U t i))).card := by
  have row := corrected_row (P := P) ha hb t
  have count := selected_prime_count pp row _ (selected_lag_sum pres ht φ skip) (one_pow p)
  exact count ▸ dvd_mul_left _ _

/-- Equal colour counts in each nonconstant coefficient. -/
theorem equal_nonzero (pp : p.Prime) (ha : IsRow p P.1) (hb : IsRow p P.2)
    (pres : PreservesPooledLags P U) (ht : t ≠ 1) {d : ℤ} (hd : d ≠ 0) :
    ∀ w ∈ roots p, ∀ v ∈ roots p, heightCount P U t d w = heightCount P U t d v := by
  intro w hw v hv
  have row := corrected_row (P := P) ha hb t
  have count {z : ℂ} (hz : z ∈ roots p) :=
    selected_prime_count pp row _ (preserves_nonzero.mp pres t ht d hd) hz
  simpa only [filter_filter, heightCount] using Nat.eq_of_mul_eq_mul_right pp.pos
    ((count hw).trans (count hv).symm)

/-- The corrected difference test is equivalent to preservation on the circle. -/
theorem preserves_iff (pp : p.Prime) (pair : P ∈ normalizedPairs p G) :
    PreservesPooledLags P U ↔ ∀ t : G, t ≠ 1 → ∀ d : ℤ, ∀ w ∈ roots p, ∀ v ∈ roots p,
      heightCount P U t d w = heightCount P U t d v := by
  constructor
  · intro pres x hx d w hw v hv
    have row := corrected_row (P := P) pair.1.1 pair.1.2.1 x
    have count {z : ℂ} (hz : z ∈ roots p) :=
      selected_prime_count pp row _ (lag_coefficients pair pres hx d) hz
    simpa only [filter_filter, heightCount] using Nat.eq_of_mul_eq_mul_right pp.pos
      ((count hw).trans (count hv).symm)
  intro test z hz x
  by_cases hx : x = 1
  · subst x
    exact congrArg₂ (· + ·) (lag_one P.1 U.1 hz) (lag_one P.2 U.2 hz)
  have row := corrected_row (P := P) pair.1.1 pair.1.2.1 x
  have total := weighted_sum pp.one_lt row (heightDifference U x) (test x hx) z
  simp only [← corrected_rephase P U x hz, corrected_sum] at total
  rw [pair.1.2.2 x hx]
  exact eq_neg_of_add_eq_zero_right total

end ConductorDescent.Interval
