module

public import RFT41C14GenericGradient

public section

/- Mutually inverse substitutions on labelled arrays. These rows
   require nonzero individual weights, not nonzero subset charges. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint.Deletion
open scoped Classical

variable {R : Type*} [CommRing R] [Algebra ℂ R]
variable {q : ℂ} {w : Mark → ℂ} {u d : Mark → R} {x : Key → R} {z : Mark → R}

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

theorem read_signed (q : ℂ) (z : Mark → R) (i : Key)
    (a : ∀ k : Key, w (.inl k) = -1) (b : ∀ k : Key, w (.inr k) = 1) :
    differential q (scale w z) i =
      (∑ j : Key, algebraMap ℂ R (q^(j.val*i.val)) * z (.inr j)) - z (.inl i) := by
  simp only [differential,scale,a,b,one_smul,neg_smul]
  simp only [Algebra.smul_def]
  rw [add_comm,sub_eq_add_neg]

end RF.T41.Fourteen.PhysicalLength.Nonresonant
