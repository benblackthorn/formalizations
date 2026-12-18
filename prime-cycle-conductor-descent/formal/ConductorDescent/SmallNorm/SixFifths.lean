module

public import ConductorDescent.SmallNorm.ShortCompletion
import ConductorDescent.SmallNorm.SixSevenths
import ConductorDescent.SmallNorm.ForcedCycle
import ConductorDescent.SmallNorm.PowerMultiplicity
import ConductorDescent.Interval.LagCounts
import ConductorDescent.Boundary.Splitting

/-!
# The six-term companion in the fifteenth-root case

Three of its four marks have fifth power one. In the ten-term
completion a triangle and a heptagon can supply at most two.
Both pentagons are then determined by the powers of the marks.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary ConductorDescent.Interval

universe u

variable {k : ℕ} {G : Type u} [Fintype G] {B : G → ℂ} {u w : ℂ}

theorem marked_fifths (hu : IsPrimitiveRoot u 5) (hw : IsPrimitiveRoot w 3) :
    (fifteenBag u w).map (· ^ 5) = ({1, w, 1, 1} : Multiset ℂ) := by
  have eq : (w ^ 2) ^ 5 = w := by
    rw [← pow_mul, show 2 * 5 = 3 * 3 + 1 by decide, pow_succ, pow_mul, hw.pow_eq_one,
      one_pow, one_mul]
  simp [fifteenBag, eq, inv_pow, hu.pow_eq_one]

private theorem sum_fifths (hw : IsPrimitiveRoot w 3) :
    (2 + 4 * w) * star (2 + 4 * w) = 12 := by
  have sw : star w = w ^ 2 := by
    rw [star_eq_inv (by decide : 3 ≠ 0) hw.pow_eq_one]
    exact ((mul_eq_one_iff_eq_inv₀ (hw.ne_zero (by decide))).mp
      ((pow_succ w 2).symm.trans hw.pow_eq_one)).symm
  rw [star_add, star_mul', sw, star_ofNat, star_ofNat]
  linear_combination 8 * third_relation hw + 16 * hw.pow_eq_one

theorem six_fifths (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 6)
    (hB : IsRow k B) (dv : 15 ∣ k) (hu : IsPrimitiveRoot u 5) (hw : IsPrimitiveRoot w 3)
    (eq : rowSum B + (fifteenBag u w).sum = 0) :
    let V := ((rowBag B).map (· ^ 5)).sum
    IsRow 15 B ∧ V * star V = 12 := by
  have len : (rowBag B + fifteenBag u w).card = 10 := by
    simp [fifteenBag, size]
  have legal : AllLetters k (rowBag B + fifteenBag u w) := by
    intro z hz
    exact (Multiset.mem_add.mp hz).elim (letters_rowBag B hB z) (fifteen_letters dv hu hw z)
  have split := short_zero_cycles ho least _ legal (by omega) (by rw [Multiset.sum_add]; exact eq)
  have prime := (by decide : Nat.Prime 5)
  have low : 3 ≤ powerCount 5 1 (rowBag B + fifteenBag u w) := by
    rw [powerCount_add]
    have many : powerCount 5 1 (fifteenBag u w) = 3 := by
      simp [powerCount, marked_fifths hu hw, Ne.symm (hw.ne_one (by decide))]
    omega
  have high : 1 ≤ powerCount 5 w (rowBag B + fifteenBag u w) := by
    rw [powerCount_add]
    have one : powerCount 5 w (fifteenBag u w) = 1 := by
      simp [powerCount, marked_fifths hu hw, hw.ne_one (by decide)]
    omega
  rcases ten_lengths ho least split len with
    ⟨_, _, a, ha, b, hb, form⟩ | ⟨_, _, a, _, b, _, form⟩
  · rw [form, powerCount_add] at low
    have := powerCount_other ho.pos.ne' prime (by decide : Nat.Prime 3) (by decide) 1 ha
    have := powerCount_other ho.pos.ne' prime (by decide : Nat.Prime 7) (by decide) 1 hb
    omega
  rw [form, powerCount_add, count_full prime (dvd_refl 5),
    count_full prime (dvd_refl 5)] at low high
  have both : (a ^ 5 = 1 ∧ b ^ 5 = w) ∨ (a ^ 5 = w ∧ b ^ 5 = 1) := by
    have := hw.ne_one (by decide)
    split_ifs at low high <;> first | omega | grind
  constructor
  · intro x
    have mem : B x ∈ rowBag B + fifteenBag u w :=
      Multiset.mem_add.mpr (.inl (Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)))
    rw [form] at mem
    change B x ^ (5 * 3) = 1
    rw [pow_mul]
    rcases Multiset.mem_add.mp mem with h | h <;> rw [cycle_power prime h] <;>
      rcases both with ⟨l, r⟩ | ⟨l, r⟩ <;> simp [l, r, hw.pow_eq_one]
  have total := congrArg (fun X : Multiset ℂ => (X.map (· ^ 5)).sum) form
  simp only [Multiset.map_add, Multiset.sum_add, marked_fifths hu hw,
    collapse prime] at total
  have value : ((rowBag B).map (· ^ 5)).sum = 2 + 4 * w := by
    rcases both with ⟨l, r⟩ | ⟨l, r⟩ <;> rw [l, r] at total <;>
      norm_num at total <;> linear_combination total
  rw [value]
  exact sum_fifths hw

end ConductorDescent.SmallNorm
