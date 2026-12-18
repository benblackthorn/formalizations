module

public import ConductorDescent.Interval.SignedDirections

/-!
# Uncovered values in one cycle

At a fixed lag and a projected ratio of order greater than three,
the two triangles supply at most four values to a cycle off the
lines of its length. Each discarded line rules out at least one
more direction.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k m r : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {L : Layout k A} {R : Layout k B} {t : G} {z h : ℂ}

theorem cycle_label (rp : r.Prime) (dv : r ∣ m) {x : ℂ}
    (hx : x ∈ cycleBag r z) : x ^ m = z ^ m := by
  obtain ⟨i,rfl⟩ := dv
  rw [pow_mul,pow_mul,cycle_power rp hx]

theorem Layout.core_bound (L : Layout k A) (hk : 0 < k) (dv : 35 ∣ m) (rp : r.Prime)
    (rd : r ∣ m) (good : NontrivialRatio (z ^ m))
    (off : z ^ r ∉ L.rails m r (z ^ m)) (t : G) :
    ((cycleBag r z).toFinset ∩ L.core t).card + (L.same m r (z ^ m)).card ≤ 2 := by
  let U := (cycleBag r z).toFinset ∩ L.core t
  have lift (y) (hy : y ∈ U) : ∃ i j x,
      L.site x = some i ∧ L.site (x*t) = some j ∧ A x * star (A (x*t)) = y :=
    Layout.mem_core.mp (mem_inter.mp hy).2
  choose! i j x src dst act using lift
  have inside (y) (hy : y ∈ U) : A (x y) * star (A (x y*t)) ∈ cycleBag r z := by
    rw [act y hy]
    exact Multiset.mem_toFinset.mp (mem_inter.mp hy).1
  have dir (y) (hy : y ∈ U) : (i y,j y) ∈ directions m L.label (z ^ m) :=
    L.dir hk dv (src y hy) (dst y hy) (cycle_label rp rd (inside y hy))
  have miss (y) (hy : y ∈ U) :
      ¬(sizes L.p L.q (i y) = r ∧ sizes L.p L.q (j y) = r) := by
    rintro ⟨l,u⟩
    exact off (mem_image.mpr ⟨(i y,j y),mem_filter.mpr ⟨dir y hy,l,u⟩,
      (L.common hk (src y hy) (dst y hy) l u).symm.trans (cycle_power rp (inside y hy))⟩)
  let D := directions m L.label (z ^ m)
  let E := L.same m r (z ^ m)
  have bound : U.card ≤ (D \ E).card := by
    apply card_le_card_of_injOn (fun y => (i y,j y))
    · intro y hy
      exact mem_sdiff.mpr ⟨dir y hy,fun h => miss y hy (mem_filter.mp h).2⟩
    intro a ha b hb eq
    obtain ⟨left,right⟩ := Prod.mk.inj eq
    exact (act a ha).symm.trans ((L.unique hk rp (miss b hb)
      ((src a ha).trans (congrArg some left)) (src b hb)
      ((dst a ha).trans (congrArg some right)) (dst b hb)
      (inside a ha) (inside b hb)).trans (act b hb))
  have sub : E ⊆ D := filter_subset _ _
  have high : D.card ≤ 2 := triangle_directions _ (L.nz hk) good
  rw [card_sdiff_of_subset sub] at bound
  exact (Nat.add_le_add_right bound E.card).trans
    (by rw [Nat.sub_add_cancel (card_le_card sub)]; exact high)

/-- All equal-length lines at the indicated label. -/
@[expose]
noncomputable def lines (L : Layout k A) (R : Layout k B) (m r : ℕ) (h : ℂ) : Finset ℂ :=
  L.rails m r h ∪ R.rails m r h

theorem Tile.deficit (tile : Tile k A B t r z) (hk : 0 < k) (dv : 35 ∣ m)
    (rd : r ∣ m) (good : NontrivialRatio (z ^ m))
    (off : z ^ r ∉ lines L R m r (z ^ m)) :
    r + (lines L R m r (z ^ m)).card ≤ 4 + cost L R t (cycleBag r z) := by
  have bound := cost_size L R t (tile.nodup hk)
  rw [card_cycleBag] at bound
  have left := L.core_bound hk dv tile.prime rd good
    (fun h => off (mem_union_left _ h)) t
  have right := R.core_bound hk dv tile.prime rd good
    (fun h => off (mem_union_right _ h)) t
  have cover : (cycleBag r z).toFinset ∩ free L R t ⊆
      ((cycleBag r z).toFinset ∩ L.core t) ∪ ((cycleBag r z).toFinset ∩ R.core t) := by
    rw [← inter_union_distrib_left]
    intro y hy
    obtain ⟨mem,h⟩ := mem_inter.mp hy
    refine mem_inter.mpr ⟨mem,(mem_insert.mp h).resolve_left ?_⟩
    rintro rfl
    exact good.ne ((cycle_label tile.prime rd (Multiset.mem_toFinset.mp mem)).symm.trans
      (one_pow _))
  have := (card_le_card cover).trans (card_union_le _ _)
  have high : (lines L R m r (z ^ m)).card ≤ (L.same m r (z ^ m)).card +
      (R.same m r (z ^ m)).card :=
    (card_union_le _ _).trans (Nat.add_le_add L.rails_bound R.rails_bound)
  omega

end ConductorDescent.Interval.SignedEven
