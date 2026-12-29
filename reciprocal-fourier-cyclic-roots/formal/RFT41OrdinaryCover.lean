module

public import RFT41OrdinaryBouquet
public import RFT41OrdinaryUnion
public import RFT41OrdinaryConvex

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {s t : Set E}

/-- Openness of the intersection relative to the specified subspace. -/
abbrev relOpen (Y U : Set E) : Prop :=
  IsOpen ((Subtype.val : ↥Y → E) ⁻¹' U)

omit [NormedSpace ℂ E] in
theorem rel_open_left {H Y : Set E} (hs : IsOpen s) (hY : Y ⊆ H) :
    relOpen Y (H ∩ s) := by
  have h : (Subtype.val : ↥Y → E) ⁻¹' (H ∩ s) = Subtype.val ⁻¹' s := by
    ext x
    exact ⟨fun hx => hx.2, fun hx => ⟨hY x.property, hx⟩⟩
  rw [relOpen, h]
  exact hs.preimage continuous_subtypeVal

/-- Exact missing comparison input: binary open-cover singular exactness
only on the finite open convex patches cut out on this gauge. -/
abbrev OpenMV (H : Set E) : Prop :=
  ∀ {p q : Set E}, Piece p → Piece q →
    relOpen (H ∩ p ∪ H ∩ q) (H ∩ p) →
    relOpen (H ∩ p ∪ H ∩ q) (H ∩ q) →
    Nonempty (Connection (H ∩ p) (H ∩ q))

theorem on_piece_union {H : Set E} (m : OpenMV H) (hs : Piece s) (ht : Piece t)
    (ha : Tame (H ∩ s : Set E)) (hb : Tame (H ∩ t : Set E))
    (hi : Tame (H ∩ (s ∩ t) : Set E)) :
    Tame (H ∩ (s ∪ t) : Set E) ∧
      singular (H ∩ (s ∪ t)) =
        singular (H ∩ s) + singular (H ∩ t) - singular (H ∩ (s ∩ t)) := by
  have hu : H ∩ s ∪ H ∩ t ⊆ H :=
    Set.union_subset Set.inter_subset_left Set.inter_subset_left
  obtain ⟨d⟩ := m hs ht (rel_open_left hs.open_set hu) (rel_open_left ht.open_set hu)
  have h : H ∩ s ∩ (H ∩ t) = H ∩ (s ∩ t) := by
    rw [Set.inter_inter_inter_comm, Set.inter_self]
  rw [← h] at hi
  rw [Set.inter_union_distrib_left, ← h]
  exact binary_union _ _ d ha hb hi

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
