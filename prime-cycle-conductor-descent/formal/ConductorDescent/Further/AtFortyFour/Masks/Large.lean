module

public import ConductorDescent.Further.AtFortyFour.Double

/-!
# Five-primary masks at order 44

An intermediate overlap is a positive multiple of five times the
number of periods. At sizes ten and twenty we apply an involution
in the quotient. The intersection acquires more periods, so it has
to be empty. The union also acquires the new period.
-/

public section

namespace ConductorDescent.FortyFour

open Finset

variable {G : Type*} [Fintype G] [CommGroup G] [DecidableEq G]

omit [DecidableEq G] in
private theorem multiple (size : Fintype.card G = 44) (s : Finset G)
    (h : 5 ∣ s.card) : 5 * Nat.card (periods s) ∣ s.card := by
  have d : Nat.card (periods s) ∣ 44 := by
    rw [← size, ← Nat.card_eq_fintype_card]
    exact (periods s).card_subgroup_dvd_card
  have cop := Nat.Coprime.of_dvd_right d (by decide : Nat.Coprime 5 44)
  exact cop.mul_dvd_of_dvd_of_dvd h (periods_dvd s)

private theorem intermediate (size : Fintype.card G = 44) (s : Finset G) (hs : 0 < s.card)
    (test : Mask s) : ∃ t, 0 < (s ∩ move s t).card ∧ (s ∩ move s t).card < s.card := by
  by_contra! bad
  have d := whole_or_empty s (card_pos.mp hs) (fun t => by
    have bound : (s ∩ move s t).card ≤ s.card := card_le_card inter_subset_left
    have := bad t
    omega)
  have hs := test 1
  rw [show move s 1 = s by ext; simp [mem_move], inter_self] at hs
  exact (by decide : ¬5 ∣ 44) (size ▸ hs.trans d)

private theorem period_bound (size : Fintype.card G = 44) (s : Finset G)
    (hs : 0 < s.card) (test : Mask s) : 5 * Nat.card (periods s) < s.card := by
  obtain ⟨t, pos, lt⟩ := intermediate size s hs test
  have d := (inter_period s t)
  have div := Subgroup.card_dvd_of_le d
  exact lt_of_le_of_lt (Nat.le_of_dvd pos
    ((Nat.mul_dvd_mul_left _ div).trans (multiple size _ (test t)))) lt

private theorem extend_mask (size : Fintype.card G = 44) (s : Finset G) (test : Mask s)
    (even : 2 ∣ Nat.card (G ⧸ periods s)) (thin : s.card ≤ 10 * Nat.card (periods s)) :
    ∃ r : Finset G, Mask r ∧ r.card = 2*s.card ∧ s.card * 2 ≤ 10 * Nat.card (periods r) := by
  obtain ⟨t, out, sq⟩ := involution s even
  have inc := double_period s t sq
  have dis : Disjoint s (move s t) := by
    rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
    by_contra! bad
    have x := Nat.le_of_dvd (Nat.pos_of_ne_zero bad) (multiple size _ (test t))
    have y := larger _ _ (inter_period s t) t out inc.1
    have z : (s ∩ move s t).card ≤ s.card := card_le_card inter_subset_left
    exact out (full_overlap s t (by omega))
  have g := larger _ _ (union_period s t) t out inc.2
  exact ⟨_, double_mask s t dis test,
    by rw [card_union_of_disjoint dis, size_move, two_mul], by omega⟩

private theorem quotient_even (size : Fintype.card G = 44) (s : Finset G)
    (hs : s.card = 10 ∨ s.card = 20) (test : Mask s) :
    2 ∣ Nat.card (G ⧸ periods s) := by
  have lt := period_bound size s (by omega) test
  have pos : 0 < Nat.card (periods s) := Nat.card_pos
  have h := (periods s).card_eq_card_quotient_mul_card_subgroup
  rw [Nat.card_eq_fintype_card (α := G), size] at h
  rcases show Nat.card (periods s) = 1 ∨ Nat.card (periods s) = 2 ∨
      Nat.card (periods s) = 3 by omega with e | e | e <;> rw [e] at h <;> omega

theorem large_mask (size : Fintype.card G = 44) (s : Finset G) (pos : s.Nonempty)
    (test : Mask s) : 15 ≤ s.card := by
  have lo := card_pos.mpr pos
  have b := period_bound size s lo test
  have rank : 0 < Nat.card (periods s) := Nat.card_pos
  have dv := test 1
  rw [show move s 1 = s by ext; simp [mem_move], inter_self] at dv
  by_contra! bad
  have eq : s.card = 10 := by omega
  obtain ⟨r, hr, e, le⟩ := extend_mask size s test
    (quotient_even size s (.inl eq) test) (by omega)
  obtain ⟨u, hu, e', _⟩ := extend_mask size r hr
    (quotient_even size r (.inr (by omega)) hr) (by omega)
  obtain ⟨t, _, lt⟩ := intermediate size u (by omega) hu
  have d := hu t
  have k := card_union_add_card_inter u (move u t)
  rw [size_move] at k
  have upper := card_le_univ (u ∪ move u t)
  omega

end ConductorDescent.FortyFour
