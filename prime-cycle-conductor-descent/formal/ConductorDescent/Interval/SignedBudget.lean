module

public import ConductorDescent.Interval.SignedCells

/-!
# Singleton cost of a rectangle

A short cycle sees only one orientation of a nontrivial rectangle.
A longer cycle could see both. A cost bound in either case gives a
bound on the entire rectangle, without any assumption on the group.
-/

public section

namespace ConductorDescent.Interval.SignedEven.Panel

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k r c : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {L : Layout k A} {R : Layout k B} {t : G} {z : ℂ} {X Y : Finset G}

theorem forward (P : Panel L) (hk : 0 < k)
    (xs : X ⊆ L.block P.i) (ys : Y ⊆ L.block P.j)
    {v : ℂ} (mem : v ∈ cells A X Y t) : v ^ 35 = P.step := by
  obtain ⟨x,hx,hy,rfl⟩ := mem_cells.mp mem
  exact P.projected hk (xs hx) (ys hy)

theorem reverse (P : Panel L) (hk : 0 < k)
    (xs : X ⊆ L.block P.i) (ys : Y ⊆ L.block P.j)
    {v : ℂ} (mem : v ∈ cells A Y X t) : v ^ 35 = P.step⁻¹ := by
  obtain ⟨x,hx,hy,rfl⟩ := mem_cells.mp mem
  rw [← inverse_product hk L.row (x*t),inv_pow,P.projected hk (xs hy) (ys hx)]

theorem volume (P : Panel L) (hk : 0 < k) (good : NontrivialRatio P.step)
    (xs : X ⊆ L.block P.i) (ys : Y ⊆ L.block P.j) :
    (∑ t ∈ univ.erase (1 : G), (both A X Y t).card) = 2 * (X.card * Y.card) := by
  have dis (t : G) : Disjoint (cells A X Y t) (cells A Y X t) := by
    apply disjoint_left.mpr
    intro v l u
    exact good.diff ((P.reverse hk xs ys u).symm.trans (P.forward hk xs ys l))
  simp only [both,card_union_of_disjoint (dis _),sum_add_distrib,cells_size hk P.diff xs ys,
    cells_size hk P.diff.symm ys xs]
  rw [mul_comm Y.card,two_mul]

theorem cycle_bound (P : Panel L) (hk : 0 < k) (good : NontrivialRatio P.step)
    (xs : X ⊆ L.block P.i) (ys : Y ⊆ L.block P.j) (rp : r.Prime) (z : ℂ) (t : G) :
    ((cycleBag r z).toFinset ∩ both A X Y t).card ≤ if r ∣ 35 then 1 else 2 := by
  let S := (cycleBag r z).toFinset
  have l := cell_one hk P.diff xs ys rp z t
  have u := cell_one hk P.diff.symm ys xs rp z t
  rw [both,inter_union_distrib_left]
  split
  · rename_i dv
    by_cases hit : (S ∩ cells A X Y t).Nonempty
    · obtain ⟨x,hx⟩ := hit
      have eq : S ∩ cells A Y X t = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro y hy
        have e := cycle_label rp dv (Multiset.mem_toFinset.mp (mem_inter.mp hx).1)
        have f := cycle_label rp dv (Multiset.mem_toFinset.mp (mem_inter.mp hy).1)
        rw [P.forward hk xs ys (mem_inter.mp hx).2] at e
        rw [P.reverse hk xs ys (mem_inter.mp hy).2] at f
        exact good.diff (f.trans e.symm)
      rw [eq,union_empty]
      exact l
    rw [not_nonempty_iff_eq_empty.mp hit,empty_union]
    exact u
  exact (card_union_le _ _).trans (Nat.add_le_add l u)

theorem budget (P : Panel L) (hk : 0 < k) (good : NontrivialRatio P.step)
    (tiles : Tiled k A B) (xs : X ⊆ L.block P.i) (ys : Y ⊆ L.block P.j)
    (pay : ∀ t, t ≠ 1 → ∀ r z, Tile k A B t r z →
      ∀ v ∈ cycleBag r z, v ∈ both A X Y t →
        c * (if r ∣ 35 then 1 else 2) ≤ cost L R t (cycleBag r z)) :
    c * (X.card * Y.card) ≤ (Fintype.card G - 1) * (L.s + R.s) := by
  have each (t : G) (ne : t ≠ 1) (r : ℕ) (z : ℂ) (tile : Tile k A B t r z) :
      c * ((cycleBag r z).toFinset ∩ both A X Y t).card ≤ cost L R t (cycleBag r z) := by
    by_cases h : ((cycleBag r z).toFinset ∩ both A X Y t).Nonempty
    · obtain ⟨v,hv⟩ := h
      obtain ⟨x,y⟩ := mem_inter.mp hv
      exact (Nat.mul_le_mul_left c (P.cycle_bound hk good xs ys tile.prime z t)).trans
        (pay t ne r z tile v (Multiset.mem_toFinset.mp x) y)
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,mul_zero]
    exact Nat.zero_le _
  have total := account tiles _ (both_hit A B X Y) each
  rw [P.volume hk good xs ys,mul_left_comm c 2,mul_left_comm (Fintype.card G - 1) 2] at total
  omega

end ConductorDescent.Interval.SignedEven.Panel
