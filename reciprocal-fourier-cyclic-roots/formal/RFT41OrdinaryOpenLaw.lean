module

public import RFT41OrdinaryQuadrants

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Finite open convex combinations under unions and intersections.
This is not a class of arbitrary noncompact strata. -/
inductive Piece : Set E → Prop
  | basic {s} : IsOpen s → Convex ℝ s → Piece s
  | join {s t} : Piece s → Piece t → Piece (s ∪ t)
  | meet {s t} : Piece s → Piece t → Piece (s ∩ t)

/-- Exactly the open valuation part of the topological input. -/
structure OpenLaw (v : Set E → ℤ) : Prop where
  empty : v ∅ = 0
  union : ∀ {s t}, Piece s → Piece t → v (s ∪ t) = v s + v t - v (s ∩ t)

/-- Union of the positive and negative regions of the linear form. -/
abbrev axial (f : E →ₗ[ℝ] ℝ) := low f ∪ high f

variable {s t : Set E} {f g : E →ₗ[ℝ] ℝ} {v : Set E → ℤ}

theorem low_piece (hf : Continuous f) : Piece (low f) :=
  .basic (isOpen_lt hf continuous_const) (low_convex f)

theorem high_piece (hf : Continuous f) : Piece (high f) :=
  .basic (isOpen_lt continuous_const hf) (high_convex f)

theorem axial_piece (hf : Continuous f) : Piece (axial f) :=
  .join (low_piece hf) (high_piece hf)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem inside_twice (s t u : Set E) : s ∩ t ∩ (s ∩ u) = s ∩ t ∩ u := by
  rw [Set.inter_inter_inter_comm, Set.inter_self, Set.inter_assoc]

theorem split_open (hv : OpenLaw v) (hs : Piece s) (hf : Continuous f) :
    v (s ∩ axial f) = v (s ∩ low f) + v (s ∩ high f) := by
  have he : s ∩ low f ∩ (s ∩ high f) = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨⟨_, hl⟩, _, hh⟩
    change f x < 0 at hl
    exact (lt_asymm hl) hh
  rw [axial, Set.inter_union_distrib_left, hv.union
    (hs.meet (low_piece hf)) (hs.meet (high_piece hf)), he, hv.empty, sub_zero]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
