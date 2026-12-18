module

public import ConductorDescent.SmallNorm.SignedPeriod
import ConductorDescent.SmallNorm.DoubleProjection
import ConductorDescent.SmallNorm.PowerPeriods
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Interval.Test
import ConductorDescent.Applications.ProjectedEnergy

/-!
# Deleting an eleven-cycle

If one row uses the eleventh roots and the other has a short
inventory, the eleventh powers in the first are constant. The
projection bound is attained at every nonidentity lag. The eleventh powers
in the second row must therefore give a single row with constant
off-peak autocorrelation minus one.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Boundary Finset ConductorDescent.Interval

universe u

variable {G : Type u} [Group G] [Fintype G] {k : ℕ} {A B : G → ℂ}

/-- A short row remaining after deletion of the other alphabet. -/
structure LoneRow (k : ℕ) (B : G → ℂ) : Prop where
  odd : Odd k
  least : 3 = k.minFac
  size : Fintype.card G = 10
  row : IsRow k B
  form : ShortRow k (rowBag B)
  lags : ∀ t : G, t ≠ 1 → autocorrelation B t = -1

private theorem cap (ho : Odd k) (size : Fintype.card G = 10)
    (pair : (A, B) ∈ legendrePairs k G) (first : IsRow 11 A)
    (second : ShortRow k (rowBag B)) (t : G) (ne : t ≠ 1) :
    ‖((rowBag (correctedList A B t)).map (· ^ 11)).sum‖ ≤ 11 := by
  have count : powerCount 11 1 (products t A) = 10 := by
    rw [power_matches ho.pos pair.1,
      filter_true_of_mem (fun x _ => (first x : A x ^ 11 = 1).trans (Eq.symm (first (x * t)))),
      card_univ, size]
  have drop : powerCount 11 1 (products t B) < 10 := by
    by_contra! full
    exact no_period ho.pos (fun i => letter_pow (pair.2.1 i)) second.power.unit ne
      (full_matches ho.pos pair.2.1 (size.trans_le full))
  have row : IsRow k (correctedList A B t) := corrected_row (P := (A, B)) pair.1 pair.2.1 t
  have bound := dense_projection ho (by decide : Nat.Prime 11) (by decide)
    (letters_rowBag _ row) (corrected_zero pair ne)
    (by rw [card_rowBag, Fintype.card_sum, Fintype.card_option, size])
    (by rw [corrected_count, count]; omega) (by rw [corrected_count, count]; omega)
  exact_mod_cast bound

private theorem equality {z : ℂ} (bound : ‖z‖ ≤ 11) (full : z.re = 11) : z = 11 := by
  have h := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply, full] at h
  apply Complex.ext
  · simpa using full
  norm_num
  nlinarith [norm_nonneg z]

theorem delete_eleven (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 10)
    (pair : (A, B) ∈ legendrePairs k G) (first : ElevenRow k (rowBag A))
    (second : ShortRow k (rowBag B)) : LoneRow k (fun x => B x ^ 11) := by
  classical
  refine ⟨ho, least, size, fun x => letter_pow (pair.2.1 x), second.power, fun t ne => ?_⟩
  let f (x : G) := ((rowBag (correctedList A B x)).map (· ^ 11)).sum
  have all (x : G) : A x ^ 11 = 1 := first.result.2.1 x
  have large : rowSum (fun x => A x ^ 11) = 10 := by simp [rowSum, all, size]
  have small : ‖rowSum (fun x => B x ^ 11)‖ = 1 := second.power.unit
  have sum : (∑ x ∈ univ.erase 1, (f x).re) = ∑ _ ∈ univ.erase (1 : G), (11 : ℝ) := by
    unfold f
    rw [← Complex.re_sum, projected_identity ho.pos pair.1 pair.2.1, large, small,
      Complex.ofReal_re, sum_const, card_erase_of_mem (mem_univ _), card_univ, size]
    norm_num
  have upper := cap ho size pair first.result.2.1 second
  have full := (sum_eq_sum_iff_of_le (s := univ.erase (1 : G)) (f := fun x => (f x).re)
    (g := fun _ => 11) (fun x hx => (Complex.re_le_norm _).trans
      (upper x (mem_erase.mp hx).1))).mp sum t (mem_erase.mpr ⟨ne, mem_univ _⟩)
  have eq := equality (upper t ne) full
  rw [powered_lag] at eq
  have peak : autocorrelation (fun x => A x ^ 11) t = 10 := by simp [autocorrelation, all, size]
  rw [peak] at eq
  linear_combination eq

/-- Adding one correction at a nonidentity lag gives a list that
splits into two triangles and a pentagon. An eleven-cycle would
make the eleventh powers periodic. -/
theorem LoneRow.split (single : LoneRow k B) {t : G} (ne : t ≠ 1) :
    Three k 3 3 5 (1 ::ₘ products t B) := by
  let R := 1 ::ₘ products t B
  have len : R.card = 11 := by simp [R, products, single.size]
  have letters : AllLetters k R := by
    intro z hz
    rcases Multiset.mem_cons.mp hz with rfl | hx
    · exact one_pow _
    obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hx
    exact letter_product_star (single.row x) (single.row (x * t))
  have zero : R.sum = 0 := by
    unfold R
    rw [Multiset.sum_cons, show (products t B).sum = -1 from single.lags t ne, add_neg_cancel]
  have cyc := short_zero_cycles single.odd single.least R letters (by omega) zero
  have next (r : ℕ) (rp : r.Prime) (rd : r ∣ k) (diff : r ≠ 3) : R.card < 3 * r := by
    have := Nat.minFac_le_of_dvd rp.two_le rd
    have := single.least
    omega
  rcases odd_partition single.odd single.least (by decide) cyc (by rw [len]; decide)
      (by omega) next with
    ⟨_, dv, a, ha, eq⟩ | ⟨r, s, rp, _, lo, le, count, form⟩
  · rw [len] at eq
    have one : 1 ∈ cycleBag 11 a := by rw [← eq]; exact Multiset.mem_cons_self _ _
    have unit : a ^ 11 = 1 := (cycle_power (by decide) one).symm.trans (one_pow _)
    have total := powerCount_cycle (by decide : Nat.Prime 11) a
    rw [unit, ← eq] at total
    have agreement : Fintype.card G ≤ powerCount 11 1 (products t B) := by
      simp only [R, powerCount, Multiset.map_cons, one_pow, Multiset.count_cons_self] at total
      rw [single.size, powerCount]
      omega
    exact (no_period single.odd.pos (fun i => letter_pow (single.row i))
      single.form.power.unit ne (full_matches single.odd.pos single.row agreement)).elim
  have four : r ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) rp
  obtain rfl : r = 3 := by omega
  obtain rfl : s = 5 := by omega
  exact form

end ConductorDescent.SmallNorm.Time.Ten
