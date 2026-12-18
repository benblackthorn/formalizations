module

public import ConductorDescent.Support.Nineteen.SignedTrace
public import ConductorDescent.Support.Nineteen.LagTotals
import ConductorDescent.Support.Nineteen.SingleNineteen
import ConductorDescent.Support.Nineteen.EraseCycles
import ConductorDescent.Support.Deletion
import ConductorDescent.Boundary.Splitting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A lower bound from the eighteen forced long cycles
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary
open scoped Classical

namespace Order19

open Interval.Nineteen (Pair)
open SmallNorm (traceList)
open Finset

variable {k q s : ℕ} {A B : Row} {R : Lags} {L : List CycleData} {X : Multiset ℂ}

theorem phase_sum (k s : ℕ) (R : Lags) (f : ℂ → ℂ) :
    phaseTotal k s R f = ∑ t, ((imagesAt k s (R t)).map f).sum := by
  simp [phaseTotal,imagesAt,Function.comp_def]

theorem phase_id (k s : ℕ) (R : Lags) :
    phaseTotal k s R id = ∑ t, (imagesAt k s (R t)).sum := by
  simp [phaseTotal,imagesAt]

theorem image_list (s : ℕ) (split : Decomposes k X L) :
    AllLetters k (imagesAt k s L) := by
  intro z hz
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (show z ∈
    (L.filter fun c => c.1 == s).map (fun c => deletePrimary k s c.2) from hz)
  exact delete_root s (split.1 c (List.mem_filter.mp hc).1).2.2

theorem base_image (hk : 0 < k) (sp : s.Prime) (ds : s ∣ k) {c : CycleData}
    (eq : c.1 = s) (base : Base c) : deletePrimary k s c.2 = 1 := by
  rw [Base,eq] at base
  rw [deleted_equal hk sp ds one_ne_zero (cycle_power sp base).symm,delete_one]

theorem image_mem (hk : 0 < k) (split : Decomposes k X L)
    (base : ∃ c ∈ L, c.1 = s ∧ Base c) : 1 ∈ imagesAt k s L := by
  obtain ⟨c,hc,rfl,h⟩ := base
  obtain ⟨p,d,_⟩ := split.1 c hc
  exact List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨hc,beq_self_eq_true _⟩,
    base_image hk p d rfl h⟩

theorem InverseLags.traced [NeZero k] (lags : InverseLags k A B R) (s : ℕ) :
    Traced k (phaseTotal k s R id) (phaseTotal k s R (normalizedTrace k)) := by
  rw [phase_id,phase_sum]
  apply Traced.sum
  intro t _
  by_cases eq : t = 1
  · rw [eq,lags.1]
    simpa [imagesAt] using (Traced.nat (k := k) 0)
  exact Traced.of_bag (image_list s (lags.2.1 t eq))

variable [NeZero k]

theorem unit_interval (least : 5 = k.minFac) {z : ℂ} (hz : z ∈ roots k) (ne : z ≠ 1) :
    -1 / 4 ≤ (normalizedTrace k z).re ∧ (normalizedTrace k z).re ≤ 1 / 16 := by
  have low (r : ℕ) (p : r.Prime) (d : r ∣ k) :=
    least.trans_le (Nat.minFac_le_of_dvd p.two_le d)
  have first : 1 < 5 := by decide
  have a := root_unit_mean_re_lower hz ne first low
  have b := root_unit_mean_re_upper hz ne first first low
    (fun _ _ p _ d _ h => (low _ p d).trans h.le)
  change -1 / 4 ≤ (rootUnitMean k z).re ∧ (rootUnitMean k z).re ≤ 1 / 16
  norm_num at a b ⊢
  exact ⟨a,b⟩

theorem trace_interval (least : 5 = k.minFac) {z : ℂ} (hz : z ∈ roots k) :
    -1 / 4 ≤ (normalizedTrace k z).re ∧ (normalizedTrace k z).re ≤ 1 := by
  by_cases eq : z = 1
  · rw [eq,show normalizedTrace k 1 = 1 from root_unit_mean_one k]
    norm_num
  obtain ⟨a,b⟩ := unit_interval least hz eq
  exact ⟨a,b.trans (by norm_num)⟩

private theorem image_floor (least : 5 = k.minFac) (letters : AllLetters k X) :
    5 * (X.count 1 : ℝ) ≤ X.card + 4 * (traceList k X).re := by
  induction X using Multiset.induction_on with
  | empty => simp [traceList]
  | @cons z X ih =>
    have pre := ih (fun x hx => letters _ (Multiset.mem_cons_of_mem hx))
    rw [traceList,Multiset.map_cons,Multiset.sum_cons,Complex.add_re,Multiset.card_cons,
      Nat.cast_add,Nat.cast_one,Multiset.count_cons,← traceList]
    by_cases eq : z = 1
    · rw [eq,root_unit_mean_one,Complex.one_re,ite_eq_left rfl,Nat.cast_add,Nat.cast_one]
      linarith
    rw [ite_eq_right (Ne.symm eq),add_zero]
    have low : -1 / 4 ≤ (rootUnitMean k z).re :=
      (unit_interval least (letters _ (by simp)) eq).1
    linarith

theorem trace_capacity (pair : Pair k A B) (mixed : Mixed k q s A)
    (lags : InverseLags k A B R) :
    90 ≤ (totalLengthCount s R : ℝ) + 4 * (phaseTotal k s R (normalizedTrace k)).re := by
  have low (t) (ht : t ∈ offlags) :
      (5 : ℝ) ≤ number s (R t) + 4 * (traceList k (imagesAt k s (R t))).re := by
    have ne := (mem_erase.mp ht).1
    have split := lags.2.1 t ne
    have pos : 1 ≤ (imagesAt k s (R t)).count 1 :=
      Multiset.one_le_count_iff_mem.mpr (image_mem pair.odd.pos split (lags.forced pair mixed ne))
    have count : (1 : ℝ) ≤ (imagesAt k s (R t)).count 1 := by exact_mod_cast pos
    have h := image_floor pair.least (image_list s split)
    rw [image_count] at h
    linarith
  have high := sum_le_sum low
  rw [sum_const,offlags_card,sum_add_distrib,← mul_sum] at high
  rw [prime_sum lags,phase_sum,Nat.cast_sum]
  have zero : ((imagesAt k s []).map (normalizedTrace k)).sum = 0 := by simp [imagesAt]
  rw [on_offlags (fun L => ((imagesAt k s L).map (normalizedTrace k)).sum) zero lags,
    Complex.re_sum]
  norm_num at high
  exact high

end Order19

end ConductorDescent.Statements
