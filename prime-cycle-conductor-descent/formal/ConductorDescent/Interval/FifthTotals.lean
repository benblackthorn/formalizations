module

public import ConductorDescent.Interval.FifthQuota

/-!
# Two totals over the seventh axis

Besides counting all required ordered pairs, count the number
of distinct directed block pairs needed. Each of six labels needs
at least two directions, since a single direction supplies at
most twenty-five terms.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k r q : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {L : Layout k A} {R : Layout k B} {t : G} {z w : ℂ}

theorem Based.pairs (h : Based k A B) (hk : 0 < k) (l : L.Pentagons) (u : R.Pentagons)
    (n : Fintype.card G = 16) :
    180 ≤ 25 * (L.sides 35 1).card + 5 * (2 * (L.vertices 35 1).card) +
      (25 * (R.sides 35 1).card + 5 * (2 * (R.vertices 35 1).card)) := by
  have cap {C : G → ℂ} (D : Layout k C) :
      (∑ z ∈ axis 7, D.tally 5 z) ≤
        25 * (D.sides 35 1).card + 5 * (2 * (D.vertices 35 1).card) := by
    simp only [Layout.tally,sum_add_distrib,← mul_sum]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ D.sum_sides) (Nat.mul_le_mul_left _ D.sum_ends)
  have bound := sum_le_sum (s := axis 7) fun _ hz => h.quota hk l u n hz
  rw [sum_const,axis_size (by decide),smul_eq_mul,sum_add_distrib] at bound
  exact bound.trans (Nat.add_le_add (cap L) (cap R))

theorem Based.directions (h : Based k A B) (hk : 0 < k) (l : L.Pentagons) (u : R.Pentagons)
    (n : Fintype.card G = 16) :
    12 ≤ (L.sides 35 1).card + 2 * (L.vertices 35 1).card +
      ((R.sides 35 1).card + 2 * (R.vertices 35 1).card) := by
  let D {C : G → ℂ} (T : Layout k C) (z : ℂ) := (T.sides 5 z).card + T.ends 5 z
  have each (z) (hz : z ∈ axis 7) : 2 ≤ D L z + D R z := by
    have q := h.quota hk l u n hz
    unfold Layout.tally at q
    unfold D
    omega
  have bound := sum_le_sum each
  rw [sum_const,axis_size (by decide),smul_eq_mul] at bound
  simp only [D,sum_add_distrib] at bound
  exact bound.trans (Nat.add_le_add (Nat.add_le_add L.sum_sides L.sum_ends)
    (Nat.add_le_add R.sum_sides R.sum_ends))

theorem Based.flat (h : Based k A B) (hk : 0 < k) (l : L.Pentagons) (u : R.Pentagons)
    (n : Fintype.card G = 16) : L.Flat 35 ∨ R.Flat 35 := by
  by_contra! bad
  have := h.pairs hk l u n
  have := L.sides_one hk bad.1
  have := R.sides_one hk bad.2
  have := L.vertex_limit 35 1
  have := R.vertex_limit 35 1
  omega

end ConductorDescent.Interval.SignedEven
