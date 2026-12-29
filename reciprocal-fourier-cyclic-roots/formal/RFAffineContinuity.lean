module

public import RFAffineInverse
import Mathlib.Topology.Algebra.Monoid

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone

open Module LocalChart Compactness Escape

namespace Patch

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} (P : Patch L) {w : I → ℂ}

omit [Fintype I] [DecidableEq I] in
theorem rep_continuous : Continuous P.representative := by
  change Continuous (fun v : P.J → ℂ => P.o + ∑ k, P.x v k • (P.b k : E))
  apply continuous_const.add
  apply continuous_finsetSum
  intro k _
  have hx : Continuous (fun v : P.J → ℂ => P.x v k) := continuous_apply (Sum.inl k)
  exact hx.smul continuous_const

omit [Fintype I] [DecidableEq I] in
theorem readings_continuous {z : E} (ho : Ordinary L z) : ContinuousAt P.readings z := by
  apply continuousAt_pi.mpr
  rintro (k | i)
  · exact (P.u k).continuous_of_finiteDimensional.continuousAt.div
      (L P.j).continuous_of_finiteDimensional.continuousAt (ho P.j)
  · exact (L P.j).continuous_of_finiteDimensional.continuousAt.div
      (L i).continuous_of_finiteDimensional.continuousAt (ho i)

omit [DecidableEq I] in
theorem image_unit (η : I → ℂ) (ht : ∑ i, η i = 0) :
    P.Zeros η = P.readings '' unitCritical L η := by
  let : Nonempty I := ⟨P.j⟩
  apply Set.ext
  intro v
  constructor
  · intro hv
    obtain ⟨ho, hc, he⟩ := P.root_to_original η ht hv
    obtain ⟨c, hn, hr⟩ := unit_representative L (w := η) ⟨ho, hc⟩
    exact ⟨_, hr, (P.readings_scale _ c hn).trans he⟩
  · rintro ⟨z, hz, rfl⟩
    exact P.original_to_root η ht hz.2.1 hz.2.2

end Patch

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Decone
