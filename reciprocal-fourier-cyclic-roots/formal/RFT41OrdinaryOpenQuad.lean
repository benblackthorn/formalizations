module

public import RFT41OrdinaryOpenLaw

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary

open Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {s : Set E} {f g : E →ₗ[ℝ] ℝ} {v : Set E → ℤ}

theorem quad_open (hv : OpenLaw v) (hs : Piece s) (hf : Continuous f) (hg : Continuous g) :
    v (s ∩ (axial f ∪ axial g)) = quad v s f g := by
  have a := hs.meet (axial_piece hf)
  have b := hs.meet (axial_piece hg)
  have c := hs.meet (low_piece hf)
  have d := hs.meet (high_piece hf)
  rw [quad, Set.inter_union_distrib_left, hv.union a b, split_open hv hs hf, split_open hv hs hg,
    inside_twice, Set.inter_right_comm s (axial f) (axial g), split_open hv b hf,
    Set.inter_right_comm s (axial g) (low f), Set.inter_right_comm s (axial g) (high f),
    split_open hv c hg, split_open hv d hg]

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Display41.Ordinary
