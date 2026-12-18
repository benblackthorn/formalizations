module

public import ConductorDescent.SmallNorm.PentagonPositions
public import ConductorDescent.SmallNorm.MomentCycles
import ConductorDescent.SmallNorm.IndexedBlocks

/-!
# Comparing two isolated sites

When the two letters have inverse seventh powers, inversion
pairs up the two orientations at complementary indices. The
resulting exponent cannot be constant for a proper nonempty
three-element subset of the seventh roots.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {m : ℕ} {D : Multiset ℂ} {w v q d : ℂ}
  {G : Type u} [CommGroup G] [Fintype G] {B : G → ℂ} {i j : G}

theorem seventh_quotient (hq : q ∈ roots 7) (hd : d ∈ roots 7) : q / d ∈ roots 7 := by
  change (q / d) ^ 7 = 1
  rw [div_pow, show q ^ 7 = 1 from hq, show d ^ 7 = 1 from hd, div_one]

theorem reciprocal_argument (nw : w ≠ 0) (nv : v ≠ 0) (d : ℂ) :
    (d / w)⁻¹ = w * v / d / v ∧ (d / v)⁻¹ = w * v / d / w := by
  constructor
  · rw [inv_div, div_right_comm, mul_div_cancel_right₀ _ nv]
  rw [inv_div, div_right_comm, mul_div_cancel_left₀ _ nw]

theorem paired_sites (sd : 7 ∣ m) (legal : AllLetters m D)
    (left : Isolated m B w i) (right : Isolated m B v j)
    (pair : w * v ∈ roots 7) (hd : d ∈ roots 7) :
    difference (w / v) (moment B D) (d / w) =
      (i / j) ^ (D.count d + D.count (w * v / d)) := by
  have nz := letter_ne_zero (by decide : 7 ≠ 0) pair
  have nw := left_ne_zero_of_mul nz
  have nv := right_ne_zero_of_mul nz
  have eq := reciprocal_argument nw nv d
  have he := seventh_quotient pair hd
  have nd := letter_ne_zero (by decide : 7 ≠ 0) hd
  have ne := letter_ne_zero (by decide : 7 ≠ 0) he
  rw [difference_apply, div_mul_div_cancel₀ nw, moment, moment, eq.1, eq.2,
    left.targets_at legal (letter_of_dvd sd hd) nd nw,
    right.targets_at legal (letter_of_dvd sd hd) nd nv,
    right.targets_at legal (letter_of_dvd sd he) ne nv,
    left.targets_at legal (letter_of_dvd sd he) ne nw, pow_add, div_pow, div_pow]
  rw [div_div_div_comm, div_eq_mul_inv _ (_ / _), inv_div]

theorem seventh_choices (legal : AllLetters 7 D) (nd : D.Nodup) (three : D.card = 3) :
    (∃ d ∈ roots 7, D.count d = 1) ∧ (∃ d ∈ roots 7, D.count d = 0) := by
  constructor
  · obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < D.card by omega)
    exact ⟨x, legal x hx, Multiset.count_eq_one_of_mem nd hx⟩
  have lt : D.toFinset.card < (cycleBag 7 1).toFinset.card := by
    rw [Multiset.toFinset_card_of_nodup nd,
      Multiset.toFinset_card_of_nodup (full_block (by decide) one_ne_zero).1,
      card_cycleBag, three]
    decide
  obtain ⟨x, hx, miss⟩ := exists_mem_notMem_of_card_lt_card lt
  exact ⟨x, (cycle_power (by decide) (Multiset.mem_toFinset.mp hx)).trans (one_pow _),
    Multiset.count_eq_zero.mpr fun h => miss (Multiset.mem_toFinset.mpr h)⟩

theorem different_exponents (odd : Odd (Fintype.card G)) (diff : i ≠ j)
    {a b : ℕ} (ha : a ≤ 2) (hb : b ≤ 2) (eq : (i / j) ^ a = (i / j) ^ b) : a = b := by
  have low : 2 < orderOf (i / j) := by
    have one : orderOf (i / j) ≠ 1 := fun h => diff (div_eq_one.mp (orderOf_eq_one_iff.mp h))
    have two : orderOf (i / j) ≠ 2 := by
      intro h
      have dv : 2 ∣ Fintype.card G := h ▸ orderOf_dvd_card (x := i / j)
      exact Nat.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr dv)
    have := orderOf_pos (i / j)
    omega
  exact pow_injOn_Iio_orderOf (ha.trans_lt low) (hb.trans_lt low) eq

theorem exclude_paired_sites (odd : Odd (Fintype.card G)) (diff : i ≠ j)
    (legal : AllLetters 7 D) (nd : D.Nodup) (three : D.card = 3) (hq : q ∈ roots 7)
    (fixed : ∀ d ∈ roots 7, ∀ e ∈ roots 7,
      (i / j) ^ (D.count d + D.count (q / d)) =
      (i / j) ^ (D.count e + D.count (q / e))) : False := by
  have pow : q ^ 4 ∈ roots 7 := letter_pow hq
  have fixedPoint : q / q ^ 4 = q ^ 4 := by
    apply (div_eq_iff (letter_ne_zero (by decide : 7 ≠ 0) pow)).mpr
    rw [← pow_add, show 4 + 4 = 7 + 1 from rfl, pow_succ, show q ^ 7 = 1 from hq, one_mul]
  have count := Multiset.nodup_iff_count_le_one.mp nd
  have same (d) (hd : d ∈ roots 7) :
      D.count (q ^ 4) + D.count (q ^ 4) = D.count d + D.count (q / d) := by
    have h := fixed _ pow _ hd
    rw [fixedPoint] at h
    exact different_exponents odd diff (Nat.add_le_add (count _) (count _))
      (Nat.add_le_add (count _) (count _)) h
  obtain ⟨⟨x, hx, hit⟩, y, hy, miss⟩ := seventh_choices legal nd three
  have := same _ hx
  have := same _ hy
  have := count (q / y)
  omega

end ConductorDescent.SmallNorm
