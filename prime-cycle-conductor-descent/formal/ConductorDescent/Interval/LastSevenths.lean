module

public import ConductorDescent.Interval.LastLengths
import ConductorDescent.SmallNorm.OutsideLabels

/-!
# Keeping only the seventh roots

Raise each letter to the power one hundred forty-three.
An aligned seven-cycle becomes precisely one copy of
the seventh roots. Each other allowed cycle becomes a
constant batch of its own length.
-/

public section

namespace ConductorDescent.Interval.Last

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {q : ℕ} {a z : ℂ}

/-- One copy of each seventh root of unity. -/
@[expose]
noncomputable def seven : Multiset ℂ := cycleBag 7 1

theorem projected (h : IsLetter 1001 a) : IsLetter 7 (a ^ 143) := by
  change (a ^ 143) ^ 7 = 1
  rw [← pow_mul]
  exact h

theorem seven_mem (hz : IsLetter 7 z) : z ∈ seven :=
  cycle_mem (by decide) one_ne_zero (Eq.trans hz (one_pow _).symm)

theorem seven_letter (hz : z ∈ seven) : IsLetter 7 z :=
  (cycle_power (by decide : Nat.Prime 7) hz).trans (one_pow _)

theorem seven_count (hz : IsLetter 7 z) : seven.count z = 1 := by
  have h : seven.Nodup := Multiset.Nodup.map
    (cycle_entry_injective (by decide : Nat.Prime 7) one_ne_zero) univ.nodup
  exact (Multiset.nodup_iff_count_le_one.mp h z).antisymm
    (Multiset.count_pos.mpr (seven_mem hz))

theorem project_seven (h : IsLetter 1001 a) : (cycleBag 7 a).map (· ^ 143) = seven := by
  have valid : a ∈ roots 1001 := h
  have eq (u : ℂ) : u ∈ powerImage 143 (cycleBag 7 a) ↔ IsLetter 7 u := by
    rw [SmallNorm.projected_member (by decide : 0 < 1001) valid (by decide) (by decide),
      show (a ^ 143) ^ 7 = 1 from projected h]
    rfl
  ext z
  by_cases hz : IsLetter 7 z
  · exact (SmallNorm.count_projected (by decide : 0 < 1001) valid (by decide) (by decide)
      ((eq z).mpr hz)).trans (seven_count hz).symm
  exact (Multiset.count_eq_zero.mpr (fun hit => hz ((eq z).mp (Multiset.mem_toFinset.mpr hit))))
    |>.trans (Multiset.count_eq_zero.mpr (mt seven_letter hz)).symm

theorem seven_prod : seven.prod = 1 := by
  change (∏ i : Fin 7, (1 : ℂ) * root 7 ^ i.val) = 1
  simp only [one_mul, prod_pow_eq_pow_sum]
  rw [show (∑ i : Fin 7, i.val) = 7 * 3 by decide, pow_mul,
    (root_primitive 7 (by decide)).pow_eq_one, one_pow]

theorem phase_letter (qp : q.Prime) (nz : a ≠ 0)
    (letters : AllLetters 1001 (cycleBag q a)) : IsLetter 1001 a :=
  letters a (cycle_mem qp nz rfl)

end ConductorDescent.Interval.Last
