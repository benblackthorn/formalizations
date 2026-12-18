module

public import ConductorDescent.Interval.Small.LargeOdd
import ConductorDescent.Interval.PackSize
import ConductorDescent.Interval.TimePowers
import ConductorDescent.SmallNorm.PowerMultiplicity

/-!
# The forced eleven-cycle and the count of 77th roots in the corrected list
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

variable {S T U V : Finset G} {t : G}

theorem count_77 (hk : 0 < k) (least : 5 = k.minFac) (h : Packing k X L) :
    powerCount 77 1 X + 14 * L.length + (if 11 ∈ L then 8 else 0) ≤ 3 * L.sum := by
  induction h with
  | nil => simp [powerCount]
  | @cons q a X L qp qd ha _ ih =>
    have lo : 5 ≤ q := least.trans_le (Nat.minFac_le_of_dvd qp.two_le qd)
    have cost : powerCount 77 1 (cycleBag q a) + 14 + (if q = 11 then 8 else 0) ≤ 3 * q := by
      have bound := powerCount_le 77 1 (cycleBag q a)
      rw [card_cycleBag] at bound
      by_cases small : q < 7
      · obtain rfl : q = 5 := by have := small_primes qp lo (by omega); omega
        rw [count_coprime hk ha (by decide) (by decide)]
        split_ifs <;> omega
      split <;> omega
    rw [List.sum_cons, List.length_cons, powerCount_add]
    have pay : (if 11 ∈ q :: L then 8 else 0) ≤
        (if 11 ∈ L then 8 else 0) + (if q = 11 then 8 else 0) := by
      by_cases mem : 11 ∈ L <;> by_cases eq : q = 11 <;> simp [mem, eq, eq_comm]
    omega

variable [Group G]

theorem eleven_overlap (hk : k ≠ 0) (n : Fintype.card G = 17)
    (row : IsRow k A) (h : Double k q 11 A) (t : G) : 3 ≤ powerCount 11 1 (products t A) := by
  obtain ⟨S, T, _, _, right, _, size, _⟩ := h.blocks hk
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < T.card by omega)
  have large : T.card ≤ powerCount 11 (A x ^ 11) (rowBag A) := by
    rw [powerCount_row, ← card_filter]
    exact card_le_card fun y hy => mem_filter.mpr ⟨mem_univ _, right.2 y hy x hx⟩
  have := overlap_bound hk row 11 (A x ^ 11) t
  omega

theorem eleven_hits (hk : k ≠ 0) (n : Fintype.card G = 17)
    (l : IsRow k A) (u : IsRow k B) (left : Double k q 11 A) (right : Double k r 11 B) (t : G) :
    8 ≤ powerCount 11 1 (rowBag (correctedList A B t)) := by
  rw [corrected_count]
  have := eleven_overlap hk n l left t
  have := eleven_overlap hk n u right t
  omega

theorem at_seventeen (ko : Odd k) (least : 5 = k.minFac) (n : Fintype.card G = 17)
    (pair : (A, B) ∈ legendrePairs k G) (left : Double k q 11 A)
    (right : Double k r 11 B) (ne : t ≠ 1) :
    ∃ L, Packing k (rowBag (correctedList A B t)) L ∧ L.sum = 36 ∧
      11 ∈ L ∧ (L.length ≤ 4 ∨ L.length = 6) := by
  obtain ⟨L, h, total, size⟩ := five_packing ko least (by omega) pair ne
  obtain ⟨_, ⟨i, odd⟩, _⟩ := h.reserve ko least
  have hit := eleven_hits ko.pos.ne' n pair.1 pair.2.1 left right t
  obtain ⟨v, hv, d⟩ := h.force (m := 11) (b := 1) ko.pos.ne'
    ((show L.length < 8 by omega).trans_le hit)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq (h.part hv).1 (by decide : Nat.Prime 11)).mp d
  exact ⟨L, h, by omega, hv, by omega⟩

end ConductorDescent.Interval.Small
