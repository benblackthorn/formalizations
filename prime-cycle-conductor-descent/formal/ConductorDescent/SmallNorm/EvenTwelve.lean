module

public import ConductorDescent.SmallNorm.CycleLengths
public import ConductorDescent.Interval.TriangleLists

/-!
# Twelve letters at least prime three

A completed companion of length twelve is balanced on triangles,
or splits as five and seven. In the former case each distinct
cube label in the appended list forces a full triangle.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Interval.Triangles

variable {k : ℕ} {X : Multiset ℂ} {a : ℂ}

private theorem nine (ho : Odd k) (least : 3 = k.minFac) (cyc : Cycles k X)
    (size : X.card = 9) : Balanced X := by
  have next (r : ℕ) (rp : r.Prime) (rd : r ∣ k) (ne : r ≠ 3) : X.card < 3 * r := by
    have := Nat.minFac_le_of_dvd rp.two_le rd
    omega
  rcases odd_partition ho least (by decide) cyc (by rw [size]; decide) (by omega) next with
    ⟨prime, _⟩ | ⟨r, s, _, _, lo, le, len, _, a, ha, _, ⟨_, _, b, hb, c, hc, rfl⟩, rfl⟩
  · exact ((by decide : ¬ Nat.Prime 9) (size ▸ prime)).elim
  obtain rfl : r = 3 := by omega
  obtain rfl : s = 3 := by omega
  exact (balanced_triangle (letter_ne_zero ho.pos.ne' ha)).add
    ((balanced_triangle (letter_ne_zero ho.pos.ne' hb)).add
      (balanced_triangle (letter_ne_zero ho.pos.ne' hc)))

theorem twelve_at_three (ho : Odd k) (least : 3 = k.minFac) (cyc : Cycles k X)
    (size : X.card = 12) : Balanced X ∨ Two k 5 7 X := by
  rcases extract_cycle cyc 3 with ⟨a, ha, Y, tail, eq⟩ | rest
  · rw [eq, Multiset.card_add, card_cycleBag] at size
    rw [eq]
    exact .inl ((balanced_triangle (letter_ne_zero ho.pos.ne' ha)).add
      (nine ho least tail (by omega)))
  have low (p : ℕ) (pp : p.Prime) (dv : p ∣ k) (ne : p ≠ 3) : 5 ≤ p := by
    have := pp.two_le
    obtain ⟨i, hi⟩ := ho.of_dvd_nat dv
    omega
  right
  cases rest with
  | nil => simp at size
  | cons p a pp pd ha ne tail =>
    rw [Multiset.card_add, card_cycleBag] at size
    have := low p pp pd ne
    rcases tail.at_most_one low (by omega) with e | ⟨q, b, qp, qd, hb, hn, e⟩
    · rw [e, Multiset.card_zero, add_zero] at size
      exact ((by decide : ¬ Nat.Prime 12) (size ▸ pp)).elim
    rw [e, card_cycleBag] at size
    have := low q qp qd hn
    obtain ⟨i, hi⟩ := ho.of_dvd_nat pd
    rcases (show (p = 5 ∧ q = 7) ∨ (p = 7 ∧ q = 5) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨pd, qd, a, ha, b, hb, by rw [e]⟩
    exact ⟨qd, pd, b, hb, a, ha, by rw [e, add_comm]⟩

theorem remove_triangle (h : Balanced X) (nz : a ≠ 0) (hit : a ∈ X) :
    ∃ Y, Balanced Y ∧ X = cycleBag 3 a + Y ∧ ∀ b ∈ X, b ^ 3 ≠ a ^ 3 → b ∈ Y := by
  have sub : cycleBag 3 a ≤ X := by
    apply Multiset.le_iff_count.mpr
    intro b
    rw [cycle_multiplicity (by decide) nz]
    split
    · rename_i eq
      rw [h _ _ eq]
      exact Multiset.count_pos.mpr hit
    exact Nat.zero_le _
  obtain ⟨Y, eq⟩ := exists_add_of_le sub
  refine ⟨Y, ?_, eq, ?_⟩
  · intro b c same
    have counts := h b c same
    rw [eq, Multiset.count_add, Multiset.count_add, balanced_triangle nz b c same] at counts
    exact Nat.add_left_cancel counts
  intro b hb diff
  rw [eq] at hb
  exact (Multiset.mem_add.mp hb).resolve_left (fun mem => diff (cycle_power (by decide) mem))

theorem last_triangle (hk : 0 < k) (legal : AllLetters k X) (h : Balanced X)
    (size : X.card = 3) : ∃ a ∈ roots k, X = cycleBag 3 a := by
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (show 0 < X.card by omega)
  obtain ⟨Y, _, eq, _⟩ := remove_triangle h (letter_ne_zero hk.ne' (legal a ha)) ha
  rw [eq, Multiset.card_add, card_cycleBag] at size
  exact ⟨a, legal a ha, by rw [eq, Multiset.card_eq_zero.mp (by omega : Y.card = 0), add_zero]⟩

end ConductorDescent.SmallNorm
