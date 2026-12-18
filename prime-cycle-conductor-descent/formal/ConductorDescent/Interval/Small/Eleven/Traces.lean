module

public import ConductorDescent.SmallNorm.TraceList
import ConductorDescent.Boundary.Splitting

/-!
# Two marks force a large normalized trace
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites

open Boundary SmallNorm Finset
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z a b c : ℂ}


theorem letter_bounds [NeZero k] (ho : Odd k) (hz : z ∈ roots k) (ne : z ≠ 1) :
    -(1/2) ≤ (rootUnitMean k z).re ∧ (rootUnitMean k z).re ≤ 1/8 := by
  have low (r : ℕ) (rp : r.Prime) (rd : r ∣ k) : 3 ≤ r :=
    odd_ge_three rp (ho.of_dvd_nat rd)
  have high (r s : ℕ) (rp : r.Prime) (_ : s.Prime) (rd : r ∣ k) (sd : s ∣ k)
      (ne : r < s) : 5 ≤ s := by
    have := low r rp rd
    obtain ⟨j,hj⟩ := ho.of_dvd_nat sd
    omega
  have l := root_unit_mean_re_lower hz ne (by decide : 1 < 3) low
  have u := root_unit_mean_re_upper hz ne (by decide : 1 < 3) (by decide : 1 < 5) low high
  norm_num at l u
  exact ⟨l,u⟩

theorem mean_bounds [NeZero k] (ho : Odd k) (legal : AllLetters k X) :
    3 * (X.count 1 : ℝ) - X.card ≤ 2 * (traceList k X).re ∧
      8 * (traceList k X).re ≤ 7 * (X.count 1 : ℝ) + X.card := by
  induction X using Multiset.induction_on with
  | empty => simp [traceList]
  | cons x X ih =>
    have u := ih (fun z hz => legal z (Multiset.mem_cons.mpr (.inr hz)))
    have l := legal x (Multiset.mem_cons_self _ _)
    rw [traceList,Multiset.map_cons,Multiset.sum_cons,Complex.add_re,
      Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    unfold traceList at u
    by_cases ne : x = 1
    · rw [ne,root_unit_mean_one,Complex.one_re,Multiset.count_cons_self,Nat.cast_add,
        Nat.cast_one]
      constructor <;> linarith
    rw [Multiset.count_cons_of_ne (Ne.symm ne)]
    have := letter_bounds ho l ne
    constructor <;> linarith

theorem copies (ho : Odd k) (left : AllLetters k X) (right : AllLetters k Y)
    (eq : X.sum = Y.sum) :
    12 * X.count 1 ≤ 4 * X.card + 7 * Y.count 1 + Y.card := by
  let : NeZero k := ⟨ho.pos.ne'⟩
  have l := (mean_bounds ho left).1
  have r := (mean_bounds ho right).2
  rw [traceList_eq left right eq] at l
  suffices 12 * (X.count 1 : ℝ) ≤ 4 * (X.card : ℝ) + 7 * (Y.count 1 : ℝ) + Y.card by
    exact_mod_cast this
  linarith

end ConductorDescent.Interval.Small.ElevenSites
