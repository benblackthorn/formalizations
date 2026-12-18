module

public import ConductorDescent.Further.AtFortyFour.Line

/-!
# How many first digits have to occur?

With one moving digit, the directed edges from its mask to the
complement form a packet. Over five, a pair of moving digits and
zero always fit a three-term progression with a moving endpoint.
-/

public section

namespace ConductorDescent.FortyFour

variable {p n : ℕ} {G : Type*} [Fintype G] [CommGroup G]

theorem active_digit (H : Higher p n G) : ∃ x, digit H x ≠ 0 := by
  obtain ⟨x, hx⟩ := H.moving
  exact ⟨x, fun h => hx ((ZMod.natCast_eq_zero_iff _ _).mp h)⟩

theorem two_digits (H : Higher p n G) (a : ZMod p) (ha : a ≠ 0) :
    ∃ y, digit H y ≠ 0 ∧ digit H y ≠ a := by
  by_contra! only
  have flip : -a ≠ a := by
    rcases H.small with rfl | rfl
    · exact (by decide : ∀ x : ZMod 3, x ≠ 0 → -x ≠ x) a ha
    · exact (by decide : ∀ x : ZMod 5, x ≠ 0 → -x ≠ x) a ha
  have hm : p ∣ p ^ (n+1) := dvd_pow_self _ (by omega)
  have hit (x) : digit H x = 0 ∨ digit H x = a := or_iff_not_imp_left.mpr (only x)
  obtain ⟨x, hx⟩ := active_digit H
  apply no_part H (fun x => digit H x = a) (size_label H hm ha) _ x (only _ hx)
  apply one_edge H _ _ hm ((active_iff a).mpr ha)
  intro i j
  change digit H i - digit H j = a ↔ digit H i = a ∧ digit H j ≠ a
  rcases hit i with e | e <;> rcases hit j with f | f <;>
    simp [e, f, flip, Ne.symm ha]

private theorem arrange (a b : ZMod 5) (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b) :
    Line a b 0 ∨ Line a 0 b ∨ Line b a 0 := by
  revert a b
  decide +kernel

theorem three_digits (H : Higher 5 n G) :
    ∃ a b c : G, digit H a ≠ 0 ∧ digit H b ≠ 0 ∧ digit H c ≠ 0 ∧
      digit H a ≠ digit H b ∧ digit H a ≠ digit H c ∧ digit H b ≠ digit H c := by
  obtain ⟨x, hx⟩ := active_digit H
  obtain ⟨y, hy, yx⟩ := two_digits H _ hx
  suffices ∃ z, digit H z ≠ 0 ∧ digit H z ≠ digit H x ∧ digit H z ≠ digit H y by
    obtain ⟨z, hz, zx, zy⟩ := this
    exact ⟨x, y, z, hx, hy, hz, Ne.symm yx, Ne.symm zx, Ne.symm zy⟩
  by_contra! h
  have either (t) : digit H t = 0 ∨ digit H t = digit H x ∨ digit H t = digit H y :=
    or_iff_not_imp_left.mpr fun bad => or_iff_not_imp_left.mpr (h t bad)
  have exclude (a : G) (b c : ZMod 5) (line : Line (digit H a) b c)
      (cover : ∀ t, digit H t = digit H a ∨ digit H t = b ∨ digit H t = c) : False :=
    off_line H (dvd_pow_self 5 (Nat.succ_ne_zero n)) _ _ _ line
      ((active_iff _).mpr (sub_ne_zero.mpr line.2.2.1))
      ((active_iff _).mpr (sub_ne_zero.mpr line.2.1)) cover a rfl
  rcases arrange _ _ hx hy (Ne.symm yx) with u | u | u
  · exact exclude x _ _ u (fun t => by have := either t; tauto)
  · exact exclude x _ _ u (fun t => or_left_comm.mp (either t))
  · exact exclude y _ _ u (fun t => by have := either t; tauto)

end ConductorDescent.FortyFour
