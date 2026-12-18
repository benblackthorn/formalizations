module

public import ConductorDescent.SmallNorm.Pentads
public import ConductorDescent.SmallNorm.ResidueWeights
public import ConductorDescent.SmallNorm.Labels
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Interval.Test

/-!
# Weighted tests for the two orbits

The two inventories use at most two and three labels, respectively.
Thus a translated test applies to each corrected lag. Summing over
the five shifts exchanging the orbits gives the crossing identity.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Boundary Finset

universe u

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ} {k : ℕ}
  {s : G → Bool} {R : Type*} [AddCommGroup R] {W : ℂ → R} {a : ℂ}

/-- The common hypotheses for the tests on two orbits. -/
structure Data (k : ℕ) (A B : G → ℂ) (s : G → Bool) : Prop where
  odd : Odd k
  pair : (A, B) ∈ legendrePairs k G
  zero : rowSum A = 0
  sides : Sides s
  left : (powerImage 105 (rowBag A)).card ≤ 2
  right : (powerImage 105 (rowBag B)).card ≤ 3

/-- Score at a single shift. -/
@[expose]
noncomputable def lag (W : ℂ → R) (A : G → ℂ) (t : G) : R :=
  ∑ x, W (A x * star (A (x * t)))

/-- Move the base test to the coset containing a. -/
@[expose]
noncomputable def translate (W : ℂ → R) (a z : ℂ) : R := W (z * star a)

theorem Data.shift (h : Data k A B s) (test : CosetWeight W) (ha : a ∈ roots k)
    (t : G) (ne : t ≠ 1) :
    lag (translate W a) A t + lag (translate W a) B t +
      (translate W a 1 + translate W a 1) = 0 := by
  let X := rowBag (correctedList A B t)
  have letters : AllLetters k X := letters_rowBag _
    (Interval.corrected_row (P := (A, B)) h.pair.1 h.pair.2.1 t)
  have zero : X.sum = 0 := Interval.corrected_zero h.pair ne
  have few : (powerImage 105 X).card ≤ 9 :=
    lag_labels h.odd.pos h.pair.1 h.pair.2.1 h.left h.right t
  have hit := test.transform h.odd few (fun z => z * star a) (fun z => z * star a ^ 105)
    (fun z hz => letter_product_star (letters z hz) ha)
    (by rw [Multiset.sum_map_mul_right, Multiset.map_id', zero, zero_mul])
    (fun _ => mul_pow _ _ _)
  dsimp only [X] at hit
  rw [rowBag, Multiset.map_map] at hit
  change (∑ x, translate W a (correctedList A B t x)) = 0 at hit
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option] at hit
  change translate W a 1 + lag (translate W a) A t +
    (translate W a 1 + lag (translate W a) B t) = 0 at hit
  rwa [add_add_add_comm, add_comm (translate W a 1 + _)] at hit

theorem Data.lag (h : Data k A B s) (test : CosetWeight W) (t : G) (ne : t ≠ 1) :
    lag W A t + lag W B t + (W 1 + W 1) = 0 := by
  have one : (1 : ℂ) ∈ roots k := one_pow k
  have eq : translate W 1 = W := by funext z; simp [translate]
  simpa only [eq] using h.shift test one t ne

private theorem across (sides : Sides s) (U : G → ℂ) (W : ℂ → R) :
    crossing W U s = ∑ t, if s t then 0 else lag W U t := by
  simp only [lag, ite_zero_sum]
  rw [crossing, sum_comm (s := univ) (t := univ) (f := fun t x =>
    if s t = true then 0 else W (U x * star (U (x * t))))]
  refine sum_congr rfl fun x _ => ?_
  rw [← Equiv.sum_comp (Equiv.mulLeft x)]
  apply sum_congr rfl
  intro t _
  change (if s x = s (x * t) then 0 else W (U x * star (U (x * t)))) = _
  simp only [sides.same]

theorem Data.translated (h : Data k A B s) (test : CosetWeight W) (ha : a ∈ roots k) :
    crossing (translate W a) A s + crossing (translate W a) B s +
      5 • (translate W a 1 + translate W a 1) = 0 := by
  rw [across h.sides, across h.sides, ← h.sides.halves.2, sum_smul,
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_eq_zero
  intro t _
  cases val : s t
  · have ne : t ≠ 1 := by rintro rfl; simp [h.sides.one] at val
    simpa using h.shift test ha t ne
  simp

theorem Data.cross (h : Data k A B s) (test : CosetWeight W) :
    crossing W A s + crossing W B s + 5 • (W 1 + W 1) = 0 := by
  have one : (1 : ℂ) ∈ roots k := one_pow k
  have eq : translate W 1 = W := by funext z; simp [translate]
  simpa only [eq] using h.translated test one

end ConductorDescent.SmallNorm.Time.Ten
