module

public import ConductorDescent.Interval.LastLinks

/-!
# Separating exceptional products

A site outside the three blocks can be the first endpoint
of one directed product and the second endpoint of one.
Every other nonbase product is counted on a block edge.
-/

public section

namespace ConductorDescent.Interval.Last

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {k q : ℕ} {G : Type u} [Group G] [Fintype G] {A : G → ℂ}
    {P : Part k} {x t : G}

/-- Sites outside the three blocks. -/
@[expose]
noncomputable def Frame.remainder (F : Frame A q) : Finset G :=
  (F.l.sites ∪ F.r.sites ∪ F.s.sites)ᶜ

/-- All products at a lag that touch an exceptional site. -/
@[expose]
noncomputable def Frame.exceptions (F : Frame A q) (t : G) : Finset ℂ :=
  F.remainder.image (term A t) ∪ F.remainder.image (fun y => term A t (y * t⁻¹))

theorem Frame.limit (F : Frame A q) (t : G) : (F.exceptions t).card ≤ 2 := by
  apply le_trans (card_union_le _ _)
  exact Nat.add_le_add (card_image_le.trans F.miss) (card_image_le.trans F.miss)

theorem Frame.endpoints (F : Frame A q) (ordinary : term A t x ∉ F.exceptions t) :
    (x ∈ F.l.sites ∨ x ∈ F.r.sites ∨ x ∈ F.s.sites) ∧
    (x * t ∈ F.l.sites ∨ x * t ∈ F.r.sites ∨ x * t ∈ F.s.sites) := by
  have l : x ∉ F.remainder := fun h =>
    ordinary (mem_union.mpr (.inl (mem_image_of_mem _ h)))
  have r : x * t ∉ F.remainder := fun h =>
    ordinary (mem_union.mpr (.inr (mem_image.mpr ⟨_, h, by rw [mul_inv_cancel_right]⟩)))
  simp only [remainder, mem_compl, mem_union, not_not, or_assoc] at l r
  exact ⟨l, r⟩

omit [Fintype G] in
private theorem internal {r : ℕ} (hk : k ≠ 0) (row : IsRow k A) (s : Slot A r)
    (hx : x ∈ s.sites) (ht : x * t ∈ s.sites) (mem : term A t x ∈ P.values) :
    P.label = 1 :=
  (P.common mem).symm.trans ((s.ratio s hk row hx ht).trans (div_self (s.nz hk row)))

theorem Frame.locate (F : Frame A q) (hk : k ≠ 0) (row : IsRow k A) (ne : P.label ≠ 1)
    (mem : term A t x ∈ P.values) (ordinary : term A t x ∉ F.exceptions t) :
    term A t x ∈ F.trail t P := by
  have in_edge {r s : ℕ} {U : Slot A r} {V : Slot A s}
      (l : x ∈ U.sites) (d : x * t ∈ V.sites) : term A t x ∈ arrow U V t P :=
    mem_filter.mpr ⟨mem, x, l, d, rfl⟩
  simp only [trail, link, mem_union]
  rcases F.endpoints ordinary with ⟨l | r | s, a | b | c⟩
  · exact (ne (internal hk row F.l l a mem)).elim
  · exact .inl (.inl (.inl (in_edge l b)))
  · exact .inr (.inl (in_edge l c))
  · exact .inl (.inl (.inr (in_edge r a)))
  · exact (ne (internal hk row F.r r b mem)).elim
  · exact .inl (.inr (.inl (in_edge r c)))
  · exact .inr (.inr (in_edge s a))
  · exact .inl (.inr (.inr (in_edge s b)))
  exact (ne (internal hk row F.s s c mem)).elim

end ConductorDescent.Interval.Last
