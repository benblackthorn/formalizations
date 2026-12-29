module

public import RFLossTags

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss

open Module Filter Topology LocalChart Compactness Escape Decone Fibre
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} {w : I → ℂ}

/-- One direction works against every nonempty strict subset; it
depends on no ordering or incidence test. -/
noncomputable abbrev direction (j i : I) : ℂ :=
  1 - if i = j then (Fintype.card I : ℂ) else 0

theorem direction_sum (j : I) (J : Finset I) :
    ∑ i ∈ J, direction j i =
      (J.card : ℂ) - if j ∈ J then (Fintype.card I : ℂ) else 0 := by
  simp [direction, Finset.sum_sub_distrib]

theorem direction_total (j : I) : ∑ i, direction j i = 0 := by
  rw [direction_sum, Finset.card_univ, ite_eq_left (Finset.mem_univ _), sub_self]

theorem direction_breaks (j : I) (J : Finset I) (hn : J.Nonempty) (hs : J ≠ Finset.univ) :
    ∑ i ∈ J, direction j i ≠ 0 := by
  rw [direction_sum]
  by_cases hj : j ∈ J
  · rw [ite_eq_left hj, ne_eq, sub_eq_zero]
    exact fun h => hs (J.card_eq_iff_eq_univ.mp (Nat.cast_injective h))
  · rw [ite_eq_right hj, sub_zero]
    exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hn).ne'

/-- Line in weight space with the given base and perturbation. -/
noncomputable abbrev pencil (w m : I → ℂ) (ε : ℂ) (i : I) : ℂ := w i + ε * m i

omit [Fintype I] [DecidableEq I] in
theorem pencil_sum (w m : I → ℂ) (J : Finset I) (ε : ℂ) :
    ∑ i ∈ J, pencil w m ε i = (∑ i ∈ J, w i) + ε * ∑ i ∈ J, m i := by
  simp only [pencil, Finset.sum_add_distrib, Finset.mul_sum]

omit [Fintype I] [DecidableEq I] in
theorem pencil_tendsto (w m : I → ℂ) :
    Tendsto (pencil w m) (𝓝 0) (𝓝 w) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have h : Tendsto (fun e : ℂ => w i + e * m i) (𝓝 0) (𝓝 (w i + 0 * m i)) :=
    tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)
  simpa only [pencil, zero_mul, add_zero] using h

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss
