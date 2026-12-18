module

public import ConductorDescent.Interval.SignedPanel

/-!
# Reading a selected rectangle at one lag

Each ordered pair of sites gives one product, at just one lag.
No prime cycle takes two products of the same mixed direction there.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k r : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {L : Layout k A} {i j : Fin 3} {X Y : Finset G} {t : G} {z : ℂ}

/-- The directed products at t with the selected endpoints. -/
@[expose]
noncomputable def cells (A : G → ℂ) (X Y : Finset G) (t : G) : Finset ℂ :=
  (X.filter fun x => x*t ∈ Y).image fun x => A x * star (A (x*t))

omit [Fintype G] in
theorem mem_cells : z ∈ cells A X Y t ↔
    ∃ x ∈ X, x*t ∈ Y ∧ A x * star (A (x*t)) = z := by
  simp [cells,and_assoc]

theorem cells_hit (A B : G → ℂ) (X Y : Finset G) (t : G) :
    cells A X Y t ⊆ (rowBag (correctedList A B t)).toFinset := by
  intro z hz
  obtain ⟨x,_,_,rfl⟩ := mem_cells.mp hz
  exact Multiset.mem_toFinset.mpr
    (Multiset.mem_map.mpr ⟨.inl (some x),mem_univ_val _,rfl⟩)

theorem cell_one (hk : 0 < k) (diff : sizes L.p L.q i ≠ sizes L.p L.q j)
    (xs : X ⊆ L.block i) (ys : Y ⊆ L.block j) (rp : r.Prime) (z : ℂ) (t : G) :
    ((cycleBag r z).toFinset ∩ cells A X Y t).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨cx,hx⟩ := mem_inter.mp ha
  obtain ⟨cy,hy⟩ := mem_inter.mp hb
  obtain ⟨x,ux,vx,rfl⟩ := mem_cells.mp hx
  obtain ⟨y,uy,vy,rfl⟩ := mem_cells.mp hy
  rw [L.across hk rp diff (L.inside.mp (xs ux)) (L.inside.mp (xs uy))
    (L.inside.mp (ys vx)) (L.inside.mp (ys vy))
    (Multiset.mem_toFinset.mp cx) (Multiset.mem_toFinset.mp cy)]

theorem cells_size (hk : 0 < k) (diff : sizes L.p L.q i ≠ sizes L.p L.q j)
    (xs : X ⊆ L.block i) (ys : Y ⊆ L.block j) :
    ∑ t ∈ univ.erase (1 : G), (cells A X Y t).card = X.card * Y.card := by
  have card (t : G) : (cells A X Y t).card = cuts X Y t := by
    apply card_image_of_injOn
    intro x hx y hy e
    obtain ⟨ux,vx⟩ := mem_filter.mp hx
    obtain ⟨uy,vy⟩ := mem_filter.mp hy
    have m : A x * star (A (x*t)) ∈ cycleBag 5 (A x * star (A (x*t))) :=
      origin hk (by decide) (letter_product_star (L.row _) (L.row _))
    exact L.across hk (by decide : Nat.Prime 5) diff
      (L.inside.mp (xs ux)) (L.inside.mp (xs uy))
      (L.inside.mp (ys vx)) (L.inside.mp (ys vy)) m
      (by change A x * star (A (x*t)) = A y * star (A (y*t)) at e; rw [← e]; exact m)
  have zero : cuts X Y 1 = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    rw [mul_one] at b
    exact diff (congrArg _ (Option.some.inj
      ((L.inside.mp (xs a)).symm.trans (L.inside.mp (ys b)))))
  simp only [card]
  have total := cuts_sum X Y
  rw [← add_sum_erase _ _ (mem_univ (1 : G)),zero,zero_add] at total
  exact total

/-- Use both orientations of a selected rectangle. -/
@[expose]
noncomputable def both (A : G → ℂ) (X Y : Finset G) (t : G) : Finset ℂ :=
  cells A X Y t ∪ cells A Y X t

theorem both_hit (A B : G → ℂ) (X Y : Finset G) (t : G) :
    both A X Y t ⊆ (rowBag (correctedList A B t)).toFinset :=
  union_subset (cells_hit _ _ _ _ _) (cells_hit _ _ _ _ _)

omit [Fintype G] [Group G] in
theorem inverse_product (hk : 0 < k) (row : IsRow k A) (x y : G) :
    (A x * star (A y))⁻¹ = A y * star (A x) := by
  rw [star_eq_inv hk.ne' (row x),star_eq_inv hk.ne' (row y),← div_eq_mul_inv,inv_div,
    div_eq_mul_inv]

end ConductorDescent.Interval.SignedEven
