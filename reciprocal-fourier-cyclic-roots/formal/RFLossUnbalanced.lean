module

public import RFLossGoodLine

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss

open Module Filter Topology LocalChart Compactness Escape Decone Fibre
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} {w : I → ℂ}

variable {m : I → ℂ} (hm : Admissible L w m)

omit [Fintype I] [DecidableEq I] in
theorem sum_stays (w m : I → ℂ) (J : Finset I) (hn : ∑ i ∈ J, w i ≠ 0) :
    ∀ᶠ ε : ℂ in 𝓝[≠] 0, ∑ i ∈ J, pencil w m ε i ≠ 0 := by
  have ht : Tendsto (fun ε => ∑ i ∈ J, pencil w m ε i) (𝓝 0) (𝓝 (∑ i ∈ J, w i)) :=
    tendsto_finsetSum J fun i _ => tendsto_pi_nhds.mp (pencil_tendsto w m) i
  exact (ht.mono_left nhdsWithin_le_nhds).eventually (isOpen_ne.mem_nhds hn)

omit [DecidableEq I] in
theorem nonzero_near (m : I → ℂ) (hn : ∀ i, w i ≠ 0) :
    ∀ᶠ ε : ℂ in 𝓝[≠] 0, ∀ i, pencil w m ε i ≠ 0 := by
  apply eventually_all.mpr
  intro i
  simpa only [Finset.sum_singleton] using
    sum_stays w m {i} (by rw [Finset.sum_singleton]; exact hn i)

include hm in
omit [FiniteDimensional ℂ E] in
theorem unbalanced_near :
    ∀ᶠ ε : ℂ in 𝓝[≠] 0, ∀ R, ¬ Active L (pencil w m ε) R := by
  apply eventually_all.mpr
  intro R
  by_cases h : ∑ i ∈ R, w i = 0
  · refine away_event.mono fun ε he ha => ?_
    have hw : Active L w R :=
      ⟨ha.1, ha.2.1, ha.2.2.1, h, ha.2.2.2.2⟩
    exact (moving_break hm ⟨R, hw⟩ ε he) ha.2.2.2.1
  · exact (sum_stays w m R h).mono fun _ he ha => he ha.2.2.2.1

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss
