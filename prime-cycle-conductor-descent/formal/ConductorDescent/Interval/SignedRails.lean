module

public import ConductorDescent.Interval.SignedBudget

/-!
# Equal-length edges in the two orientations

If just two blocks have the indicated prime length, their two
directed edges have inverse labels. For a label distinct from its
inverse, at most one of these edges contributes. The inverse label
gives the inverse line.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k r : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {L : Layout k A} {R : Layout k B} {h v : ℂ} {i j : Fin 3}

theorem Layout.offdiag (L : Layout k A) (hk : 0 < k) (ne : h ≠ 1)
    (mem : (i,j) ∈ directions 35 L.label h) : i ≠ j := by
  intro eq
  have e : L.label i ^ 35 / L.label j ^ 35 = h := (mem_filter.mp mem).2
  rw [eq,div_self (pow_ne_zero _ (L.nz hk j))] at e
  exact ne e.symm

theorem Layout.rev (L : Layout k A) (mem : (i,j) ∈ directions 35 L.label h) :
    (j,i) ∈ directions 35 L.label h⁻¹ := by
  have e : L.label i ^ 35 / L.label j ^ 35 = h := (mem_filter.mp mem).2
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_univ _⟩,
    (inv_div _ _).symm.trans (congrArg Inv.inv e)⟩

theorem Layout.twins (L : Layout k A) (hk : 0 < k) (mem : (i,j) ∈ L.same 35 r h)
    (ne : h ≠ 1) : L.p = r ∧ (L.q = r ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) := by
  obtain ⟨dir,x,y⟩ := mem_filter.mp mem
  have diff := L.offdiag hk ne dir
  change sizes L.p L.q i = r at x
  change sizes L.p L.q j = r at y
  fin_cases i <;> fin_cases j <;> first | exact (diff rfl).elim | simp_all [sizes]

theorem Layout.same_bound (L : Layout k A) (hk : 0 < k) (good : NontrivialRatio h) (r : ℕ) :
    (L.same 35 r h).card ≤ if L.p = r then if L.q = r then 2 else 1 else 0 := by
  by_cases left : L.p = r
  · rw [ite_eq_left left]
    by_cases right : L.q = r
    · rw [ite_eq_left right]
      exact (card_filter_le _ _).trans (triangle_directions _ (L.nz hk) good)
    rw [ite_eq_right right]
    have one (i j : Fin 3) (a : (i,j) ∈ L.same 35 r h) (b : (j,i) ∈ L.same 35 r h) : False :=
      good.diff ((mem_filter.mp (L.rev (mem_filter.mp a).1)).2.symm.trans
        (mem_filter.mp (mem_filter.mp b).1).2)
    apply card_le_one.mpr
    rintro ⟨i,j⟩ a ⟨x,y⟩ b
    rcases (L.twins hk a good.ne).2.resolve_left right with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases (L.twins hk b good.ne).2.resolve_left right with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      first | rfl | exact (one _ _ a b).elim
  rw [ite_eq_right left]
  apply Nat.le_zero.mpr
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  rintro ⟨i,j⟩ mem
  exact left (L.twins hk mem good.ne).1

theorem line_bound (L : Layout k A) (R : Layout k B) (hk : 0 < k)
    (good : NontrivialRatio h) (r : ℕ) :
    (lines L R 35 r h).card ≤
      (if L.p = r then if L.q = r then 2 else 1 else 0) +
        (if R.p = r then if R.q = r then 2 else 1 else 0) :=
  (card_union_le _ _).trans (Nat.add_le_add
    (L.rails_bound.trans (L.same_bound hk good r)) (R.rails_bound.trans (R.same_bound hk good r)))

theorem Layout.rail_inv (mem : v ∈ L.rails 35 r h) : v⁻¹ ∈ L.rails 35 r h⁻¹ := by
  obtain ⟨⟨i,j⟩,e,rfl⟩ := mem_image.mp mem
  obtain ⟨dir,l,u⟩ := mem_filter.mp e
  exact mem_image.mpr ⟨(j,i),mem_filter.mpr ⟨L.rev dir,u,l⟩,(inv_div _ _).symm⟩

theorem line_inv (mem : v ∈ lines L R 35 r h) : v⁻¹ ∈ lines L R 35 r h⁻¹ := by
  rcases mem_union.mp mem with hit | hit
  · exact mem_union_left _ (Layout.rail_inv hit)
  exact mem_union_right _ (Layout.rail_inv hit)

theorem line_reverse (L : Layout k A) (R : Layout k B) (r : ℕ) (h : ℂ) :
    (lines L R 35 r h⁻¹).card = (lines L R 35 r h).card := by
  have low (x : ℂ) : (lines L R 35 r x).card ≤ (lines L R 35 r x⁻¹).card :=
    card_le_card_of_injOn Inv.inv (fun _ h => line_inv h) inv_injective.injOn
  exact le_antisymm (by simpa using low h⁻¹) (low h)

end ConductorDescent.Interval.SignedEven
