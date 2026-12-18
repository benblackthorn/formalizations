module

public import ConductorDescent.Interval.FifthBound
import ConductorDescent.SmallNorm.OutsideLabels
import ConductorDescent.Interval.PowerImages

/-!
# Two different projected cycle lengths

Two cycles of distinct prime lengths greater than five require at least
the sum of their lengths less one distinct fifth powers. An outside cycle
using at most one singleton puts the fifth powers of all ordinary products
on its own axis.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k r q : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {L : Layout k A} {R : Layout k B} {t : G} {z w : ℂ}

theorem Tile.allow (tile : Tile k A B t r z) (L : Layout k A) (R : Layout k B) :
    cost L R t (cycleBag r z) ≤ 4 := by
  have := tile.cost_le L R
  have := L.shape.one
  have := R.shape.one
  omega

theorem Tile.coexist (left : Tile k A B t r z) (right : Tile k A B t q w) (hk : 0 < k)
    (a : 7 ≤ r) (b : 7 ≤ q) (ne : r ≠ q) {U : Finset ℂ}
    (x : powerImage 5 (cycleBag r z) ⊆ U) (y : powerImage 5 (cycleBag q w) ⊆ U) :
    r + q ≤ U.card + 1 := by
  by_contra! small
  exact ne (same_outside hk left.letter right.letter left.prime right.prime
    (left.cop a) (right.cop b) x y small).1

theorem Tile.pair_bound (left : Tile k A B t r z) (right : Tile k A B t q w) (hk : 0 < k)
    (l : L.Pentagons) (u : R.Pentagons) (a : 7 ≤ r) (b : 7 ≤ q) (ne : r ≠ q) :
    r + q ≤ 18 := by
  let X := rowBag (correctedList A B t)
  have sub : powerImage 5 X ⊆ usual L R ∪ bills L R t X :=
    labels_pay _ _ _ _ _ (fun _ _ e => usual_mem hk l u e)
  have high := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (usual_le L R) ((bills_le _ _ _ _).trans (allowance L R t))))
  have incl {Y : Multiset ℂ} (e : Y ≤ X) : powerImage 5 Y ⊆ powerImage 5 X := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hv)
    exact Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨x,Multiset.mem_of_le e hx,rfl⟩)
  have := left.coexist right hk a b ne (incl left.sub) (incl right.sub)
  have := L.shape.one
  have := R.shape.one
  omega

theorem Tile.pair_cost (left : Tile k A B t r z) (right : Tile k A B t q w) (hk : 0 < k)
    (l : L.Pentagons) (u : R.Pentagons) (a : 7 ≤ r) (b : 7 ≤ q) (ne : r ≠ q) :
    r + q ≤ 14 + cost L R t (cycleBag r z) + cost L R t (cycleBag q w) := by
  let X := cycleBag r z
  let Y := cycleBag q w
  let D := usual L R ∪ bills L R t X
  let E := bills L R t Y
  have h : (D ∪ E).card ≤ 13 + cost L R t X + cost L R t Y :=
    (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add (usual_le L R) (bills_le _ _ _ _))) (bills_le _ _ _ _))
  have cover (W) := labels_pay L R t W (usual L R) (fun _ _ e => usual_mem hk l u e)
  have x : powerImage 5 X ⊆ D ∪ E := (cover X).trans subset_union_left
  have y : powerImage 5 Y ⊆ D ∪ E :=
    (cover Y).trans (union_subset_union subset_union_left (by exact fun _ h => h))
  have := left.coexist right hk a b ne x y
  change r + q ≤ 14 + cost L R t X + cost L R t Y
  omega

theorem Layout.core_on (hk : 0 < k) (p : L.Pentagons) (flat : L.Flat (5*r))
    (mem : z ∈ L.core t) : (z ^ 5) ^ r = 1 := by
  obtain ⟨i,j,x,hx,hy,rfl⟩ := Layout.mem_core.mp mem
  rw [L.common hk hx hy (p i) (p j),div_pow,← pow_mul,← pow_mul,
    (div_eq_one_iff_eq (pow_ne_zero _ (L.nz hk j))).mpr (flat i j)]

theorem Tile.different (left : Tile k A B t r z) (right : Tile k A B t q w)
    (hk : 0 < k) (least : 5 = k.minFac) (l : L.Pentagons) (u : R.Pentagons)
    (a : 11 ≤ r) (b : 7 ≤ q) (ne : r ≠ q) :
    2 ≤ cost L R t (cycleBag r z) := by
  by_contra! small
  obtain ⟨v,d⟩ := left.cheap hk least l u a (by omega)
  let U := (powerImage 5 (cycleBag q w)).filter fun x => x ^ r = 1
  have cover (x) (hx : x ∈ cycleBag q w) (e : x ∈ free L R t) : x ^ 5 ∈ U := by
    refine mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨x,hx,rfl⟩),?_⟩
    rcases mem_insert.mp e with rfl | e
    · simp
    exact (mem_union.mp e).elim (Layout.core_on hk l v) (Layout.core_on hk u d)
  have low : U.card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have m (a : ℂ) := projected_member (c := a) hk right.letter right.prime (right.cop b)
    exact equal_powers ((Nat.coprime_primes left.prime right.prime).mpr ne) left.prime.pos
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      ((m _).mp (mem_filter.mp hx).1 |>.trans ((m _).mp (mem_filter.mp hy).1).symm)
  have := right.fifth_bound hk b U cover
  have := right.allow L R
  omega

end ConductorDescent.Interval.SignedEven
