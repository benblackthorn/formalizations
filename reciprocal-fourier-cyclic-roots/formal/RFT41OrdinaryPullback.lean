module

public import RFT41OrdinaryGap

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

universe u

variable {A : Type u} [TopologicalSpace A] (s t : Set A)

/-- Openness relative to the union of the two subspaces. -/
abbrev OpenInside (V : Set A) : Prop :=
  IsOpen ((Subtype.val : ↥(s ∪ t) → A) ⁻¹' V)

theorem gap_map (hs : OpenInside s t s) (ht : OpenInside s t t)
    (n : ℕ) (x : simplexQ.{u} n ⟶ TopCat.of (s ∪ t : Set A)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p q, (x p).val ∉ s → (x q).val ∉ t →
      ε ≤ dist (coQ n p) (coQ n q) := by
  let U := (Subtype.val : ↥(s ∪ t) → A) ⁻¹' s
  let V := (Subtype.val : ↥(s ∪ t) → A) ⁻¹' t
  have hu : IsOpen (x ⁻¹' U) := IsOpen.preimage x.hom.continuous hs
  have hv : IsOpen (x ⁻¹' V) := IsOpen.preimage x.hom.continuous ht
  exact gap_pair n hu hv (fun p => (x p).property)

theorem fit_thin (d n : ℕ) (x : simplexQ.{u} d ⟶ TopCat.of (s ∪ t : Set A))
    {r ε : ℝ} (hr : 0 ≤ r) (hr' : r < ε)
    (he : ∀ p q, (x p).val ∉ s → (x q).val ∉ t → ε ≤ dist (coQ d p) (coQ d q))
    (f : simplexQ.{u} n ⟶ simplexQ.{u} d) (hf : ThinQ d n r f) :
    fits s t n (f ≫ x) := by
  by_cases h : ∀ p, (x (f p)).val ∈ s
  · exact Or.inl h
  obtain ⟨p, hp⟩ := not_forall.mp h
  right
  intro q
  by_contra hq
  exact not_lt_of_ge (he (f p) (f q) hp hq) ((thin_distance d n hr f hf p q).trans_lt hr')

theorem small_mesh (d n : ℕ) (x : simplexQ.{u} d ⟶ TopCat.of (s ∪ t : Set A))
    {r ε : ℝ} (hr : 0 ≤ r) (hr' : r < ε)
    (he : ∀ p q, (x p).val ∉ s → (x q).val ∉ t → ε ≤ dist (coQ d p) (coQ d q))
    (z : cq (simplexQ.{u} d) n) (hz : z ∈ meshQ d n r) :
    act x n z ∈ smallRange s t n := by
  refine mesh_map d n r _ _ ?_ z hz
  intro f hf
  rw [atom_act]
  exact cell_covered s t n _ (fit_thin s t d n x hr hr' he f hf) (ULift.up (1 : ℚ))

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
