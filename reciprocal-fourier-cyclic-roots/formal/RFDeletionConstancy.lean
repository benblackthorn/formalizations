module

public import RFDeletionWalls
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.LocallyConstant.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Deletion

open Module Filter Topology Escape Decone Loss

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E}
  {w m : I → ℂ}

theorem constant_on_line (P : Patch L) (hn : ∀ i, L i ≠ 0)
    (hw : Good L w) (hm : ∑ i, m i = 0) :
    ∀ x y : ↥((bad L w m)ᶜ), finrank ℂ (P.Scheme (pencil w m x.val)) =
      finrank ℂ (P.Scheme (pencil w m y.val)) := by
  let U := (bad L w m)ᶜ
  have hr : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  have hu : IsConnected U :=
    (bad_finite hw hm).countable.isConnected_compl_of_one_lt_rank hr
  let : PreconnectedSpace U := Subtype.preconnectedSpace hu.2
  let f (x : U) := finrank ℂ (P.Scheme (pencil w m x.val))
  have hf : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro x
    have hx : Good L (pencil w m x.val) := Classical.byContradiction x.property
    have ht : Tendsto (fun y : U => y.val - x.val) (𝓝 x) (𝓝 0) := by
      simpa only [sub_self] using
        (continuous_subtypeVal.tendsto x).sub (tendsto_const_nhds (x := x.val))
    filter_upwards [ht.eventually (same_near P hn hx hm)] with y hy
    rw [shift] at hy
    exact hy
  exact hf.apply_eq_of_preconnectedSpace

/-- For fixed original forms and fixed decone, any two good weights
give the same finite scheme length. No rank or simplicity condition. -/
theorem same_length (P : Patch L) (hn : ∀ i, L i ≠ 0) {v : I → ℂ}
    (hw : Good L w) (hv : Good L v) :
    Module.Finite ℂ (P.Scheme w) ∧ Module.Finite ℂ (P.Scheme v) ∧
      finrank ℂ (P.Scheme w) = finrank ℂ (P.Scheme v) := by
  let d := fun i => v i - w i
  have hd : ∑ i, d i = 0 := by
    simp only [d, Finset.sum_sub_distrib, hw.2.1, hv.2.1, sub_zero]
  have h₁ : pencil w d 1 = v := by
    funext i
    change w i + 1 * (v i - w i) = v i
    rw [one_mul, add_comm, sub_add_cancel]
  have hx : (0 : ℂ) ∈ (bad L w d)ᶜ := by
    change ¬ ¬ Good L (pencil w d 0)
    rw [at_zero]
    exact not_not.mpr hw
  have hy : (1 : ℂ) ∈ (bad L w d)ᶜ := by
    change ¬ ¬ Good L (pencil w d 1)
    rw [h₁]
    exact not_not.mpr hv
  refine ⟨(conservation P (hypotheses hn hw) d (admissible hw hd)).1,
    (conservation P (hypotheses hn hv) d (admissible hv hd)).1, ?_⟩
  have h := constant_on_line P hn hw hd ⟨0, hx⟩ ⟨1, hy⟩
  change finrank ℂ (P.Scheme (pencil w d 0)) = finrank ℂ (P.Scheme (pencil w d 1)) at h
  rw [at_zero, h₁] at h
  exact h

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Deletion
