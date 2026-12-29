module

public import Cyc22EraseDegreeGradient

public section

/- Mutually inverse substitutions on labelled arrays. These rows
   require nonzero individual weights, not nonzero subset charges. -/
noncomputable section
namespace Cyc22.LengthInterface.Nonresonant
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Deletion
open scoped BigOperators Classical

variable {R : Type*} [CommRing R] [Algebra ℂ R]
variable {q : ℂ} {w : Mark → ℂ} {u d : Mark → R} {x : G → R} {z : Mark → R}

theorem graph_of_weighted (total : (∑ s, w s) = 0) (h : Weighted q w x z) :
    Deletion.Graph (V q) origin w (forms q x) (scale w z) :=
  ⟨(linear_iff q (forms q x) (scale w z)).mpr ⟨rfl,omitted total h⟩,h.anchor,scaled_row h⟩

theorem weighted_of_graph (nw : ∀ s, w s ≠ 0)
    (h : Deletion.Graph (V q) origin w u d) :
    Weighted q w (readTime u) (unscale w d) := by
  obtain ⟨hu,hd⟩ := (linear_iff q u d).mp h.linear
  refine ⟨h.anchor,?_,?_⟩
  · intro s
    rw [hu,unscale,mul_smul_comm,h.rows,Algebra.smul_def,← map_mul,
      inv_mul_cancel₀ (nw s),map_one]
  · intro i _
    rw [scale_unscale nw]
    exact hd i

theorem graph_return (nw : ∀ s, w s ≠ 0)
    (h : Deletion.Graph (V q) origin w u d) :
    forms q (readTime u) = u ∧ scale w (unscale w d) = d :=
  ⟨((linear_iff q u d).mp h.linear).1,scale_unscale nw d⟩

theorem weighted_return (nw : ∀ s, w s ≠ 0) (q : ℂ) (x : G → R) (z : Mark → R) :
    readTime (forms q x) = x ∧ unscale w (scale w z) = z :=
  ⟨rfl,unscale_scale nw z⟩

theorem generic_nonzero (ok : Admissible w) (s : Mark) : w s ≠ 0 := by
  by_cases h : s = origin
  · subst s
    exact Interval.other_nonzero ok (Ne.symm off_anchor)
  · exact Interval.other_nonzero ok h

theorem original_derivative (q : ℂ) (z : Mark → R) (i : G) :
    differential q (scale w z) i =
      w (.inl i) • z (.inl i) +
        ∑ j : G, algebraMap ℂ R (q^(j.val*i.val)) * (w (.inr j) • z (.inr j)) := by
  simp only [differential,scale,original,Algebra.smul_def]

end Cyc22.LengthInterface.Nonresonant
end
