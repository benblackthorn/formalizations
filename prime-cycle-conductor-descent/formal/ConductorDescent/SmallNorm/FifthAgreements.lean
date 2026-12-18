module

public import ConductorDescent.SmallNorm.FifteenConfinement
public import ConductorDescent.SmallNorm.FifthCounts
import ConductorDescent.Interval.PrimeInventory

/-!
# The fifth-power populations of the two rows

In the first row the pentagon gives five equal fifth powers and
each triangle gives one more of each of the three possible values.
This fixes the total number of agreements. For the second row
the elementary square bound for three populations suffices.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven

open Boundary ConductorDescent.Interval Finset

universe u

variable {G : Type u} [Fintype G] {A B : G → ℂ} {k : ℕ}

private theorem common (fixed : Confined 15 A) {z w : ℂ}
    (l : z ∈ rowBag A) (r : w ∈ rowBag A) : z ^ 15 = w ^ 15 := by
  obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp l
  obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp r
  exact fixed x y

theorem first_agreements (hk : 0 < k) (size : Fintype.card G = 11)
    (fixed : Confined 15 A) (first : Three k 3 3 5 (rowBag A)) :
    agreements 5 (rowBag A) = 57 ∧ ∃ z, powerCount 5 z (rowBag A) = 7 := by
  obtain ⟨_, a, ha, _, ⟨_, _, b, hb, c, hc, rfl⟩, shape⟩ := first
  have center {p : ℕ} {u : ℂ} (pp : p.Prime) (hu : u ∈ roots k) :
      u ∈ cycleBag p u := cycle_mem pp (letter_ne_zero hk.ne' hu) rfl
  have ma : a ∈ rowBag A := by
    rw [shape]
    exact Multiset.mem_add.mpr (.inl (center (by decide) ha))
  have mb : b ∈ rowBag A := by
    rw [shape]
    exact Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl (center (by decide) hb))))
  have mc : c ∈ rowBag A := by
    rw [shape]
    exact Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inr (center (by decide) hc))))
  have count (z : ℂ) (hz : z ∈ rowBag A) : powerCount 5 (z ^ 5) (rowBag A) =
      2 + (if z ^ 5 = c ^ 5 then 1 else 0) * 5 := by
    have tri (u : ℂ) (hu : u ∈ roots k) (mem : u ∈ rowBag A) :
        powerCount 5 (z ^ 5) (cycleBag 3 u) = 1 := by
      rw [count_coprime hk hu (by decide) (by decide), ← pow_mul, ← pow_mul,
        show z ^ (5 * 3) = u ^ (5 * 3) from common fixed hz mem, ite_eq_left rfl]
    rw [shape, powerCount_add, powerCount_add, tri a ha ma, tri b hb mb,
      count_full (by decide) dvd_rfl]
    split <;> split <;> first | omega | grind
  have main := count c mc
  rw [ite_eq_left rfl] at main
  refine ⟨?_, c ^ 5, main⟩
  have total := sum_congr (s₁ := univ) rfl
    (fun i hi => count (A i) (Multiset.mem_map_of_mem _ hi))
  rw [sum_add_distrib, sum_const, card_univ, size, smul_eq_mul, ← sum_mul,
    ← powerCount_row, main] at total
  rw [agreements, rowBag, Multiset.map_map]
  exact total

theorem second_agreements (size : Fintype.card G = 11) (second : IsRow 15 B) :
    39 ≤ agreements 5 (rowBag B) ∧ agreements 5 (rowBag B) ≤ 121 := by
  let S := (cycleBag 3 1).toFinset
  let c := fun z => powerCount 5 z (rowBag B)
  have mem (x) : B x ^ 5 ∈ S := Multiset.mem_toFinset.mpr (cycle_mem (by decide : Nat.Prime 3)
    one_ne_zero (by rw [← pow_mul, one_pow]; exact second x))
  have few : S.card ≤ 3 :=
    (Multiset.toFinset_card_le _).trans_eq (card_cycleBag 3 1)
  have total : ∑ z ∈ S, c z = 11 := by
    simp only [c, powerCount_row]
    rw [sum_comm]
    simp [mem, size]
  have eq : agreements 5 (rowBag B) = ∑ z ∈ S, c z * c z := by
    have sub (z : ℂ) : c z * c z = ∑ x, if B x ^ 5 = z then c z else 0 := by
      conv_lhs => lhs; rw [show c z = _ from powerCount_row 5 z B]
      rw [sum_mul]
      simp
    simp only [sub]
    rw [sum_comm, agreements, rowBag, Multiset.map_map]
    simp only [sum_ite_eq, mem, ite_true]
    rfl
  rw [eq]
  constructor
  · have low := sum_le_sum (s := S) fun z _ => show 6 * c z ≤ c z * c z + 9 by
      nlinarith [sq_nonneg ((c z : ℤ) - 3)]
    rw [← mul_sum, sum_add_distrib, total, sum_const, smul_eq_mul] at low
    omega
  have le (z : ℂ) : c z ≤ 11 := (powerCount_le _ _ _).trans_eq ((card_rowBag _).trans size)
  exact (sum_le_sum (s := S) fun z _ => Nat.mul_le_mul_left (c z) (le z)).trans_eq
    (by rw [← sum_mul, total]; decide)

variable [Group G]

theorem lag_counts (hk : 0 < k) (size : Fintype.card G = 11)
    (pair : (A, B) ∈ legendrePairs k G) (fixed : Confined 15 A)
    (second : IsRow 15 B) {z : ℂ} (many : powerCount 5 z (rowBag A) = 7)
    (t : G) (ne : t ≠ 1) :
    powerCount 5 1 (rowBag (correctedList A B t)) = 8 ∨
      powerCount 5 1 (rowBag (correctedList A B t)) = 18 := by
  refine counts (X := rowBag (correctedList A B t)) ?_ (corrected_zero pair ne)
    (lag_product hk pair.1 pair.2.1 t) ?_ ?_
  · apply letters_rowBag
    rintro ((_ | x) | (_ | x))
    · exact one_pow _
    · change (A x * star (A (x * t))) ^ 15 = 1
      rw [star_eq_inv hk.ne' (pair.1 _), ← div_eq_mul_inv, div_pow, fixed x (x * t),
        div_self (pow_ne_zero _ (letter_ne_zero hk.ne' (pair.1 _)))]
    · exact one_pow _
    change (B x * star (B (x * t))) ^ 15 = 1
    rw [mul_pow, ← star_pow, show B x ^ 15 = 1 from second _, show B (x * t) ^ 15 = 1 from second _,
      star_one, mul_one]
  · simp [card_rowBag, size]
  have le := overlap_bound (A := A) hk.ne' pair.1 5 z t
  rw [corrected_count]
  omega

end ConductorDescent.SmallNorm.Time.Eleven
