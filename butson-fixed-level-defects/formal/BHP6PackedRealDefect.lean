module

public import BHP6PackedUpper
public import BHP6PackedCircle

public section

namespace BHP6.SignedBase

open Complex

/-- The real assertion in the dephased convention of the displayed board.
Four explicit velocities give the lower bound. Injectivity into the
ordered physical kernel and the two signed minors give the upper bound.
This argument does not invoke the structural dimension result. -/
theorem printed_real_defect (c : ℂ) (hc : ‖c‖ = 1) :
    BHP6.Dita.defect ofRealHom c = 4 := by
  have h : c.re*c.re + c.im*c.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hc, one_pow]
  have bounds := defect_sandwich _ _ h
  have lower := physical_circle_rank _ _ h
  have dim := (physical c.re c.im).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at dim
  have upper : Module.finrank ℝ ↥((physical c.re c.im).mulVecLin.ker) ≤ 4 := by omega
  exact le_antisymm (bounds.2.trans upper) bounds.1

end BHP6.SignedBase
