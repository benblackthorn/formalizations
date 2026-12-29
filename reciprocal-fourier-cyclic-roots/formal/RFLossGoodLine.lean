module

public import RFLossPencil

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss

open Module Filter Topology LocalChart Compactness Escape Decone Fibre
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} {w : I → ℂ}

/-- Balanced perturbation whose sum on every active set is nonzero. -/
structure Admissible (L : I → Dual ℂ E) (w m : I → ℂ) : Prop where
  total : ∑ i, m i = 0
  moves : ∀ R, Active L w R → ∑ i ∈ R, m i ≠ 0

theorem outside_active (a : Plan L w) (R : Finset I) (ha : Active L w R) :
    R ≠ Finset.univ := by
  have he := (a R ha).outside
  rw [(a R ha).support] at he
  intro h
  have hu : ∀ i, i ∈ R := by rw [h]; exact fun i => Finset.mem_univ i
  exact Finset.mem_compl.mp he (hu _)

theorem direction_good (a : Plan L w) (j : I) : Admissible L w (direction j) :=
  ⟨direction_total j, fun R ha => direction_breaks j R ha.1 (outside_active a R ha)⟩

variable {m : I → ℂ} (hm : Admissible L w m)

include hm in
omit [FiniteDimensional ℂ E] in
theorem moving_total (ht : ∑ i, w i = 0) (ε : ℂ) :
    ∑ i, pencil w m ε i = 0 := by
  rw [pencil_sum, ht, hm.total, mul_zero, zero_add]

include hm in
omit [FiniteDimensional ℂ E] in
theorem moving_break (r : Boundary L w) (ε : ℂ) (he : ε ≠ 0) :
    ∑ i ∈ r.val, pencil w m ε i ≠ 0 := by
  rw [pencil_sum, r.property.2.2.2.1, zero_add]
  exact mul_ne_zero he (hm.moves _ r.property)

theorem away_event : ∀ᶠ ε : ℂ in 𝓝[≠] 0, ε ≠ 0 := self_mem_nhdsWithin

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss
