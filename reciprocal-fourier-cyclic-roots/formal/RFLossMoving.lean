module

public import RFLossPacket

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss

open Module Filter Topology LocalChart Compactness Escape Decone Fibre
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {L : I → Module.Dual ℂ E} {w : I → ℂ}
  {R : Finset I} (A : Entry L w R)

/-- A unique chart zero in the neighbourhood with finite local factor of length one. -/
abbrev Branch (η : I → ℂ) (U : Set (Idx A → ℂ)) : Prop :=
  ∃ v ∈ U, chartZero A η v ∧ Module.Finite ℂ (PointFactor (chartSystem A η) v) ∧
    FreeBasis.pointLength (chartSystem A η) v = 1 ∧
    ∀ r ∈ U, chartZero A η r → r = v

theorem same_pencil (m : I → ℂ) (ε : ℂ) :
    A.D.deform m ε = pencil w m ε := by
  change (fun i => A.D.w i + ε * m i) = _
  rw [A.weights]

theorem moving_window (m : I → ℂ) (O : Set E) (ho : IsOpen O) (hp : A.P.u ∈ O) :
    ∃ U : Set (Idx A → ℂ), IsOpen U ∧ centre A ∈ U ∧ U ⊆ ambientPoint A ⁻¹' O ∧
      ∀ᶠ ε : ℂ in 𝓝[≠] 0, Branch A (pencil w m ε) U := by
  have hc : centre A ∈ ambientPoint A ⁻¹' O := by
    rw [Set.mem_preimage, ambient_centre]
    exact hp
  obtain ⟨U, hu, hpu, hsub, he⟩ := moving_branch A.P (basisAt A) A.normal_ne m
    (ambientPoint A ⁻¹' O) (ho.preimage (ambient_continuous A)) hc
  refine ⟨U, hu, hpu, hsub, (he.filter_mono nhdsWithin_le_nhds).mono ?_⟩
  intro ε hε
  rw [same_pencil A] at hε
  exact hε

/-- Test for membership of the lifted chart coordinates in the given neighbourhood. -/
abbrev onChart (U : Set (Idx A → ℂ)) : Test I E := fun η z => chart A η z ∈ U

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Loss
