module

public import ConductorDescent.Support.Nineteen.UniqueCrossing
import ConductorDescent.SmallNorm.InverseCounts
import ConductorDescent.SmallNorm.OutsideLabels
import ConductorDescent.Support.Cycles.Lists
import ConductorDescent.Interval.LagCounts
import ConductorDescent.Boundary.Splitting

/-!
# One count per long cycle and five for a matching pentagon
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary
open scoped Classical

namespace Order19

open Interval.Nineteen (Pair)
open ConductorDescent.Interval

variable {k q : ℕ} {A B : Row} {R : Lags} {H : Display A B} {e : Edge} {t : Time}

private theorem cycle_tally {X : Multiset ℂ} {L : List CycleData} {z : ℂ}
    (split : Decomposes k X L)
    (weight : ∀ c ∈ L, powerCount 5 z (cycleBag c.1 c.2) =
      (if c.1 = q then 1 else 0) + 5 * (if c.1 = 5 ∧ c.2 ^ 5 = z then 1 else 0)) :
    powerCount 5 z X = number q L + 5 * pentagonsAt L z := by
  induction L generalizing X with
  | nil => simp [split.2,powerCount,number,pentagonsAt]
  | cons c L ih =>
    obtain ⟨_,_,_,Y,rfl,tail⟩ := Decomposes.cons_iff.mp split
    have rest := ih tail (fun d hd => weight d (List.mem_cons_of_mem _ hd))
    rw [powerCount_add,weight c (by simp),rest]
    simp only [pentagonsAt,number,List.map_cons,List.countP_cons,List.count_cons,
      beq_iff_eq,decide_eq_true_eq]
    split_ifs <;> omega

theorem Single.count (h : Single H R q e) (pair : Pair k A B)
    (lags : InverseLags k A B R) (long : LongPrime R q) (t : Time) :
    crossings H e t = number q (R t) + 5 * pentagonsAt (R t) (label H e) := by
  rw [← h.power_count pair]
  by_cases ne : t = 1
  · rw [ne,SmallNorm.away_identity pair.odd.pos pair.row pair.swap.row h.2.1,lags.1]
    rfl
  have split := lags.2.1 t ne
  apply cycle_tally split
  intro c hc
  obtain ⟨pp,dv,letter⟩ := split.1 c hc
  have low := pair.least.trans_le (Nat.minFac_le_of_dvd pp.two_le dv)
  have large := long.1
  by_cases five : c.1 = 5
  · have diff : c.1 ≠ q := by omega
    rw [ite_eq_right diff,five]
    by_cases same : c.2 ^ 5 = label H e
    · rw [← same,powerCount_cycle Nat.prime_five]
      simp
    have nil : powerCount 5 (label H e) (cycleBag 5 c.2) = 0 := by
      apply Multiset.count_eq_zero_of_notMem
      intro mem
      obtain ⟨w,hw,eq⟩ := Multiset.mem_map.mp mem
      exact same ((cycle_power Nat.prime_five hw).symm.trans eq)
    simp [same,nil]
  have high : 5 < c.1 := by omega
  have miss : ¬ c.1 ∣ 5 := Nat.not_dvd_of_pos_of_lt (by decide) high
  by_cases eq : c.1 = q
  · have full := (H.long_labels pair lags hc (by omega)).2
    have mem : label H e ∈ (fun w : ℂ => w ^ 5) '' {w | w ∈ cycleBag c.1 c.2} := by
      rw [full,eq]
      exact h.2.2.1
    have count := SmallNorm.count_projected pair.odd.pos letter pp
      (pp.coprime_iff_not_dvd.mpr miss)
      (c := label H e) (Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr mem))
    simp only [count,ite_eq_left eq,five,false_and,ite_false,mul_zero,add_zero]
  have nil : powerCount 5 (label H e) (cycleBag c.1 c.2) = 0 := by
    apply Multiset.count_eq_zero_of_notMem
    intro mem
    obtain ⟨w,hw,hit⟩ := Multiset.mem_map.mp mem
    exact (h.2.2.2.2 t c hc high eq w hw).1 hit
  simp [nil,five,eq]

end Order19

end ConductorDescent.Statements
