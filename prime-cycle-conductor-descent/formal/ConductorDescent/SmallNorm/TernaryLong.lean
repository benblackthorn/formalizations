module

public import ConductorDescent.SmallNorm.TernaryTriangle

/-!
# Two readings with three classes

The inverse of the long direction supplies two occurrences in
one column. The other reading must supply at least three, so its
long direction is forced. Neither short side can then join a long
one. Four short occurrences remain, and each occupied class would
have to contain exactly three of the four.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Eleven.Ternary.DenseCases

variable {P Q : Tally} {x y z u v w : ℂ}

theorem Triangle.needs_three (p : Triangle P x y z) (h : Paired P Q) :
    3 ≤ Q 15 z⁻¹ := by
  by_contra! small
  have e := p.inverse_total rfl p.long.inv
  have b := h _ p.long.inv (by omega)
  have a := p.inverse_column
  unfold Balance at b
  omega

theorem Triangle.opposite (p : Triangle P x y z) (q : Triangle Q u v w) (h : Paired P Q) :
    (z⁻¹) ^ 15 = w ^ 15 := by
  by_contra ne
  exact (p.needs_three h).not_gt (Nat.lt_succ_of_le (q.small p.long.inv ne))

theorem Triangle.separate (p : Triangle P x y z) (q : Triangle Q u v w) (h : Paired P Q) :
    x ^ 15 ≠ z ^ 15 ∧ y ^ 15 ≠ z ^ 15 := by
  have e := q.inverse_total (q.opposite p h.swap).symm p.long
  have k := q.bound p.long
  obtain ⟨a, b⟩ := p.principal
  have l := hit_le 15 z x
  have r := hit_le 15 z y
  have f := hit_le 5 z x
  have g := hit_le 5 z y
  have less : P 5 z ≤ 4 := by
    by_contra! high
    exact p.not_equal (pos_of_hit (by omega)) (pos_of_hit (by omega))
  have ok := h _ p.long (by omega)
  unfold Balance at ok
  exact ⟨neg_of_hit (by omega), neg_of_hit (by omega)⟩

private theorem three_short (p : Triangle P x y z) (q : Triangle Q u v w) (h : Paired P Q) :
    hit 15 x x + hit 15 x y + hit 15 x u + hit 15 x v = 3 := by
  have ne := (p.separate q h).1
  have a := p.short p.left ne p.left_ne
  have b := q.short p.left (by rw [← p.opposite q h]; exact p.left_ne)
    (by rw [q.opposite p h.swap]; exact ne)
  have l := hit_le 15 x y
  have m := hit_le 15 x u
  have r := hit_le 15 x v
  have e := hit_self 15 x
  have ok := h _ p.left (by omega)
  unfold Balance at ok
  omega

private theorem same_short
    (a : hit 15 x x + hit 15 x y + hit 15 x u + hit 15 x v = 3)
    (b : hit 15 y y + hit 15 y x + hit 15 y u + hit 15 y v = 3) :
    y ^ 15 = x ^ 15 := by
  by_contra ne
  rw [hit_self, hit_neg ne] at a
  rw [hit_self, hit_neg (Ne.symm ne)] at b
  have lu := hit_le 15 x u
  have lv := hit_le 15 x v
  have hu : u ^ 15 = x ^ 15 := pos_of_hit (by omega)
  have hv : v ^ 15 = x ^ 15 := pos_of_hit (by omega)
  rw [hit_neg (show u ^ 15 ≠ y ^ 15 by rw [hu]; exact (Ne.symm ne)),
    hit_neg (show v ^ 15 ≠ y ^ 15 by rw [hv]; exact (Ne.symm ne))] at b
  omega

theorem exclude_triangles (p : Triangle P x y z) (q : Triangle Q u v w) (h : Paired P Q) :
    False := by
  have a := three_short p q h
  have b := three_short p.flip q h
  have c := three_short q p h.swap
  have d := three_short q.flip p h.swap
  have yx := same_short a b
  have ux : u ^ 15 = x ^ 15 := same_short (u := y) (v := v) (by omega) (by omega)
  have vx : v ^ 15 = x ^ 15 := same_short (u := y) (v := u) (by omega) (by omega)
  rw [hit_self, hit_pos yx, hit_pos ux, hit_pos vx] at a
  omega

end ConductorDescent.SmallNorm.Time.Eleven.Ternary.DenseCases
