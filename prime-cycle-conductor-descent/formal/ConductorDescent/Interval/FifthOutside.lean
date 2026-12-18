module

public import ConductorDescent.Interval.FifthWeights
import ConductorDescent.Interval.SignedOnlyShort

/-!
# Eliminating every outside length for two positive rows

A seven and a different outside prime require at least four
singleton terms between them. The weight equation would need
a second outside cycle, which cannot also be supplied.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k r q : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {L : Layout k A} {R : Layout k B} {t : G} {z w : ℂ}

theorem Tile.alone (first : Tile k A B t r z) (hk : 0 < k) (least : 5 = k.minFac)
    (l : L.Pentagons) (u : R.Pentagons) (n : Fintype.card G = 16)
    (big : 11 ≤ r) (none : ¬∃ w, Tile k A B t 7 w) : False := by
  have atLeast (w) (tile : Tile k A B t r w) : r-13 ≤ cost L R t (cycleBag r w) := by
    have := tile.low hk l u (by omega)
    omega
  obtain ⟨a,b,c,e,h,s⟩ := first.weights L R n 5 (r-13) (fun q w tile => by
    rcases first.options tile hk least l u big with rfl | ⟨rfl,_⟩ | rfl
    · exact .inl rfl
    · exact (none ⟨w,tile⟩).elim
    exact .inr (.inr ⟨rfl,atLeast _ tile⟩)) (atLeast _ first)
  have upper := first.limit L R hk least big
  have := L.shape.one
  have := R.shape.one
  have small : r = 11 ∨ r = 13 ∨ r = 17 := by
    have prime := first.prime
    by_contra! no
    rcases show r = 12 ∨ r = 14 ∨ r = 15 ∨ r = 16 by omega with rfl | rfl | rfl | rfl <;>
      revert prime <;> decide
  rcases small with rfl | rfl | rfl <;> omega

theorem Tile.eleven (first : Tile k A B t 11 z) (seven : Tile k A B t 7 w)
    (hk : 0 < k) (least : 5 = k.minFac) (l : L.Pentagons) (u : R.Pentagons)
    (n : Fintype.card G = 16) : False := by
  have two (x) (tile : Tile k A B t 11 x) :=
    tile.different seven hk least l u (by decide) (by decide) (by decide)
  by_cases cheap : ∃ x, Tile k A B t 11 x ∧ cost L R t (cycleBag 11 x) ≤ 2
  · obtain ⟨x,eleven,few⟩ := cheap
    obtain ⟨a,b,c,e,h,s⟩ := first.weights L R n 2 2 (fun q y tile => by
      rcases first.options tile hk least l u (by decide) with rfl | ⟨rfl,_⟩ | rfl
      · exact .inl rfl
      · have := eleven.pair_cost tile hk l u (by decide) (by decide) (by decide)
        exact .inr (.inl ⟨rfl,by omega⟩)
      exact .inr (.inr ⟨rfl,two _ tile⟩)) (two _ first)
    rcases show c = 1 ∨ c = 2 by omega with rfl | rfl <;> omega
  have high (x) (tile : Tile k A B t 11 x) : 3 ≤ cost L R t (cycleBag 11 x) :=
    Nat.lt_of_not_ge fun e => cheap ⟨x,tile,e⟩
  obtain ⟨a,b,c,e,h,s⟩ := first.weights L R n 0 3 (fun q y tile => by
    rcases first.options tile hk least l u (by decide) with rfl | ⟨rfl,_⟩ | rfl
    · exact .inl rfl
    · exact .inr (.inl ⟨rfl,Nat.zero_le _⟩)
    exact .inr (.inr ⟨rfl,high _ tile⟩)) (high _ first)
  omega

theorem short_of_pentagons (hk : 0 < k) (least : 5 = k.minFac)
    (l : L.Pentagons) (u : R.Pentagons) (n : Fintype.card G = 16)
    (tiles : Tiled k A B) : ShortLags k A B := by
  intro t ne
  by_contra no
  obtain ⟨r,z,Y,rp,rd,hz,big,cy,eq⟩ := outside_part least (tiles t ne) no
  have tile : Tile k A B t r z := ⟨rp,rd,hz,Y,cy,eq⟩
  by_cases seven : ∃ w, Tile k A B t 7 w
  · obtain ⟨w,hit⟩ := seven
    have := tile.options hit hk least l u big
    obtain rfl : r = 11 := by omega
    exact tile.eleven hit hk least l u n
  exact tile.alone hk least l u n big seven

end ConductorDescent.Interval.SignedEven
