module

public import ConductorDescent.Interval.Upper.EdgeBand

/-!
# The two rows cannot supply all the required directions

Erasing one from the common set leaves at least q − 1 labels.
Each costs at least 2j in the count of directed edges, charging
j per edge between cycles and one per edge at a singleton.
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}

open Time

theorem power_multiple (rp : r.Prime) (cyc : Uniform k r X) (z : ℂ) :
    r ∣ powerCount r z X := by
  induction cyc with
  | nil => simp [powerCount]
  | cons s a _ _ _ same _ ih =>
    subst s
    rw [powerCount_add]
    refine dvd_add ?_ ih
    by_cases eq : z = a ^ r
    · rw [eq, powerCount_cycle rp]
    have no : powerCount r z (cycleBag r a) = 0 := by
      apply Multiset.count_eq_zero.mpr
      intro mem
      obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp mem
      exact eq (cycle_power rp hw)
    rw [no]
    exact dvd_zero _

variable [Group G]

theorem triple_limit (hk : k ≠ 0) (ha : IsRow k A) (hb : IsRow k B)
    (rp : r.Prime) (qp : q.Prime) (diff : q ≠ r) (low : 13 ≤ q)
    (pos : 0 < j) (many : 3 * j < r) (size : Fintype.card G = 3 * r + 1)
    (l : Blocks r A) (v : Blocks r B)
    (split : ∀ t, t ≠ 1 → ∃ Y Z, rowBag (correctedList A B t) = Y + Z ∧
      Uniform k r Y ∧ Uniform k q Z ∧ Z.card = j * q) :
    (q - 1) * (2 * j) ≤ j * 12 + 12 := by
  obtain ⟨S, cap, all⟩ := support hk ha hb l v
  have sizeS : S.card < 2 * q := by omega
  have inst : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨s, ns⟩ := exists_ne (1 : G)
  obtain ⟨Y, Z, eq, _, second, count⟩ := split s ns
  have left := all s
  rw [eq] at left
  obtain ⟨T, base⟩ := band_of_uniform hk qp ((Nat.coprime_primes qp rp).mpr diff)
    second (count ▸ Nat.mul_pos pos qp.pos) (fun z hz => left z (Multiset.mem_add.mpr (.inr hz)))
  have countT := base.2.1
  have lower : q - 1 ≤ (T.erase 1).card := by
    by_cases mem : 1 ∈ T
    · rw [card_erase_of_mem mem, countT]
    rw [erase_eq_of_notMem mem, countT]
    omega
  refine (Nat.mul_le_mul_right _ lower).trans
    (total_limit hk ha hb l v rp.pos many size (T.erase 1) (notMem_erase _ _) ?_)
  intro z hz t nt
  obtain ⟨L, R, cut, first, last, len⟩ := split t nt
  have ok := all t
  rw [cut] at ok
  have exact_count := band_count hk qp rp diff last len
    (fun u hu => ok u (Multiset.mem_add.mpr (.inr hu))) sizeS base (mem_erase.mp hz).2
  obtain ⟨m, val⟩ := power_multiple rp first z
  exact ⟨m, by rw [cut, powerCount_add, exact_count, val, add_comm]⟩

end ConductorDescent.Interval.Upper
