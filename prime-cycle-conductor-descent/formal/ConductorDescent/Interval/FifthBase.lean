module

public import ConductorDescent.Interval.FifthSevens

/-!
# The seventh axis for two positive rows

A shifted heptagon would require at least three singleton terms.
It also forces both triangles to vary, leaving at least two
singleton terms required on the other heptagon.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k r q : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {L : Layout k A} {R : Layout k B} {t : G} {z w : ℂ}

theorem Tile.forces_variation (tile : Tile k A B t 7 z) (hk : 0 < k)
    (least : 5 = k.minFac) (l : L.Pentagons) (u : R.Pentagons) (bad : z ^ 35 ≠ 1) :
    ¬L.Flat 35 ∧ ¬R.Flat 35 := by
  have good := nontrivial_ratio hk least (letter_pow tile.letter) bad
  have h := tile.supply hk l u (by decide)
  change 7 ≤ (if z ^ 35 = 1 then 1 else 0) + (L.sides 35 (z ^ 35)).card +
    (R.sides 35 (z ^ 35)).card + cost L R t (cycleBag 7 z) at h
  rw [ite_eq_right bad] at h
  have := tile.allow L R
  have := L.sides_two (m := 35) hk good
  have := R.sides_two (m := 35) hk good
  constructor
  · intro v
    have := L.sides_empty hk v bad
    omega
  intro v
  have := R.sides_empty hk v bad
  omega

theorem Tile.shift (tile : Tile k A B t 7 z) (hk : 0 < k)
    (least : 5 = k.minFac) (l : L.Pentagons) (u : R.Pentagons) (bad : z ^ 35 ≠ 1) :
    3 ≤ cost L R t (cycleBag 7 z) := by
  have := tile.nonbase hk least l u (by decide) bad
  omega

theorem Tile.two_vary (tile : Tile k A B t 7 z) (hk : 0 < k)
    (least : 5 = k.minFac) (l : L.Pentagons) (u : R.Pentagons)
    (v : ¬L.Flat 35) (d : ¬R.Flat 35) : 2 ≤ cost L R t (cycleBag 7 z) := by
  by_cases eq : z ^ 35 = 1
  · have h := tile.supply hk l u (by decide)
    change 7 ≤ (if z ^ 35 = 1 then 1 else 0) + (L.sides 35 (z ^ 35)).card +
      (R.sides 35 (z ^ 35)).card + cost L R t (cycleBag 7 z) at h
    rw [eq,ite_eq_left rfl] at h
    have := L.sides_one hk v
    have := R.sides_one hk d
    omega
  exact (by decide : 2 ≤ 3).trans (tile.shift hk least l u eq)

theorem Tile.pair_base (tile : Tile k A B t 7 z) (other : Tile k A B t 7 w)
    (hk : 0 < k) (least : 5 = k.minFac) (l : L.Pentagons) (u : R.Pentagons)
    (few : cost L R t (cycleBag 7 z) + cost L R t (cycleBag 7 w) ≤ 4) :
    z ^ 35 = 1 := by
  by_contra bad
  obtain ⟨v,d⟩ := tile.forces_variation hk least l u bad
  have := tile.shift hk least l u bad
  have := other.two_vary hk least l u v d
  omega

theorem ShortLags.based (lag : ShortLags k A B) (hk : 0 < k) (least : 5 = k.minFac)
    (n : Fintype.card G = 16) (l : L.Pentagons) (u : R.Pentagons) : Based k A B := by
  intro t ne
  obtain ⟨z,w,S,left,right,s,e⟩ := lag.sevens n ne
  have charge := allowance L R t
  rw [e,cost_add,cost_add] at charge
  have := L.shape.one
  have := R.shape.one
  exact ⟨z,w,S,left,right,s,e,left.pair_base right hk least l u (by omega),
    right.pair_base left hk least l u (by omega)⟩

end ConductorDescent.Interval.SignedEven
