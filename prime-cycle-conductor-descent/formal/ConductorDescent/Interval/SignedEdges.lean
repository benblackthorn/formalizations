module

public import ConductorDescent.Interval.SignedForce

/-!
# Ratios of the edges in each triangle

There are two directed edges of equal length in each mixed
triangle, and four mixed edges. Repeated ratios decrease the
number of available labels.
-/

public section

namespace ConductorDescent.Interval.SignedEven

open Boundary Finset SmallNorm
open scoped Classical

universe u

variable {k r : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {L : Layout k A} {R : Layout k B} {h z : ℂ} {i j : Fin 3}

namespace Layout

variable (L : Layout k A)

/-- The label of an oriented edge. -/
@[expose]
noncomputable def ratio (e : Fin 3 × Fin 3) : ℂ :=
  L.label e.1 ^ 35 / L.label e.2 ^ 35

/-- The six possible directed edge labels. -/
@[expose]
noncomputable def edges : Finset ℂ := (univ : Finset (Fin 3)).offDiag.image L.ratio

/-- Edge labels between blocks of the same length. -/
@[expose]
noncomputable def equal : Finset ℂ :=
  ((univ : Finset (Fin 3)).offDiag.filter fun e =>
    sizes L.p L.q e.1 = sizes L.p L.q e.2).image L.ratio

/-- Edge labels between blocks of different lengths. -/
@[expose]
noncomputable def mixed : Finset ℂ :=
  ((univ : Finset (Fin 3)).offDiag.filter fun e =>
    sizes L.p L.q e.1 ≠ sizes L.p L.q e.2).image L.ratio

theorem dir_mem (e : (i,j) ∈ directions 35 L.label h) (ne : i ≠ j) : h ∈ L.edges :=
  mem_image.mpr ⟨(i,j),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,ne⟩,(mem_filter.mp e).2⟩

theorem inv_mem (mem : h ∈ L.edges) : h⁻¹ ∈ L.edges := by
  obtain ⟨⟨x,y⟩,f,rfl⟩ := mem_image.mp mem
  exact mem_image.mpr ⟨(y,x),mem_offDiag.mpr ⟨mem_univ _,mem_univ _,
    (mem_offDiag.mp f).2.2.symm⟩,(inv_div _ _).symm⟩

theorem exact_edge (mem : h ∈ L.edges) (diff : h ∉ L.equal) : h ∈ L.mixed := by
  obtain ⟨⟨x,y⟩,f,rfl⟩ := mem_image.mp mem
  exact mem_image.mpr ⟨(x,y),mem_filter.mpr
    ⟨f,fun eq => diff (mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨f,eq⟩,rfl⟩)⟩,rfl⟩

theorem equal_of_line (hk : 0 < k) (ne : h ≠ 1) (mem : z ∈ L.rails 35 r h) : h ∈ L.equal := by
  obtain ⟨⟨x,y⟩,e,_⟩ := mem_image.mp mem
  obtain ⟨dir,l,u⟩ := mem_filter.mp e
  exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_offDiag.mpr
    ⟨mem_univ _,mem_univ _,L.offdiag hk ne dir⟩,l.trans u.symm⟩,(mem_filter.mp dir).2⟩

theorem edges_bound : L.edges.card ≤ 6 := card_image_le.trans (by decide)

theorem equal_bound : L.equal.card ≤ if L.p = L.q then 6 else 2 := by
  apply card_image_le.trans
  split
  · exact (card_filter_le _ _).trans (by decide)
  rename_i ne
  have eq (e : Fin 3 × Fin 3) : sizes L.p L.q e.1 = sizes L.p L.q e.2 ↔
      (e.1 = 2 ↔ e.2 = 2) := by
    obtain ⟨x,y⟩ := e
    fin_cases x <;> fin_cases y <;> simp [sizes,ne,Ne.symm ne]
  simp only [eq]
  decide

theorem mixed_bound : L.mixed.card ≤ 4 := by
  apply card_image_le.trans
  have incl : ((univ : Finset (Fin 3)).offDiag.filter fun e =>
      sizes L.p L.q e.1 ≠ sizes L.p L.q e.2) ⊆
      ((univ : Finset (Fin 3)).offDiag.filter fun e => e.1 = 2 ∨ e.2 = 2) := by
    rintro ⟨x,y⟩ mem
    obtain ⟨e,ne⟩ := mem_filter.mp mem
    refine mem_filter.mpr ⟨e,?_⟩
    fin_cases x <;> fin_cases y <;> simp [sizes] at ne ⊢
  exact (card_le_card incl).trans (by decide)

theorem select (mem : h ∈ L.mixed) : ∃ P : Panel L, P.step = h ∨ P.step = h⁻¹ := by
  obtain ⟨⟨x,y⟩,f,rfl⟩ := mem_image.mp mem
  have ne : sizes L.p L.q x ≠ sizes L.p L.q y := (mem_filter.mp f).2
  rcases L.allowed x with a | a
  · exact ⟨⟨x,y,a,(L.allowed y).resolve_left (fun b => ne (a.trans b.symm))⟩,.inl rfl⟩
  exact ⟨⟨y,x,(L.allowed y).resolve_right (fun b => ne (a.trans b.symm)),a⟩,
    .inr (inv_div _ _).symm⟩

end Layout

end ConductorDescent.Interval.SignedEven
