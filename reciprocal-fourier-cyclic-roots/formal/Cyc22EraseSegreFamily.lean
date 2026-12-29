module

public import Cyc22EraseSegreRestrict
public import Cyc22ErasePatchRows

public section

/- Coordinates before saturation on a common affine section:
   F i j = X_i D_j and H i j = X_i U_j. No scalar point
   identities or annihilator minors are inferred from a rank. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
open scoped BigOperators Classical

variable {R T : Type} [CommRing R] [Algebra ℂ R] [CommRing T] [Algebra ℂ T]
variable {q : ℂ}

/-- Deformed matrix pair with balanced weights and rank-one compatibility equations. -/
structure SegreFamily (q : ℂ) (R : Type) [CommRing R] [Algebra ℂ R] where
  /-- Base parameter of a Segre family. -/
  s : R
  /-- Radial scale of a Segre family. -/
  g : R
  /-- Time matrix of the Segre family. -/
  F : G → G → R
  /-- Second matrix entering the frequency and annihilation equations. -/
  H : G → G → R
  /-- Time weights carried by the Segre family. -/
  μ : G → ℂ
  /-- Frequency weights carried by the Segre family. -/
  ν : G → ℂ
  balanced : (∑ i, μ i) + (∑ j, ν j) = 0
  time : ∀ i, F i i = g * (1 + s * algebraMap ℂ R (μ i))
  freq : ∀ j, fwd q (fun i => H i j) j = g * (-1 + s * algebraMap ℂ R (ν j))
  annihilate : ∀ i j, F i j + dual q (H i) j = 0
  minor : ∀ L I i j, F i I * F L j = F L I * F i j
  mixed : ∀ L I i j, F i I * H L j = F L I * H i j

namespace SegreFamily

/-- Transport of a Segre family along a complex algebra homomorphism. -/
@[expose] def push (m : SegreFamily q R) (ρ : R →ₐ[ℂ] T) : SegreFamily q T where
  s := ρ m.s
  g := ρ m.g
  F i j := ρ (m.F i j)
  H i j := ρ (m.H i j)
  μ := m.μ
  ν := m.ν
  balanced := m.balanced
  time i := by rw [m.time,map_mul,map_add,map_one,map_mul,ρ.commutes]
  freq j := by
    have eqn := congrArg ρ (m.freq j)
    simp only [fwd,map_sum,map_mul,map_add,map_neg,map_one,ρ.commutes] at eqn
    exact eqn
  annihilate i j := by
    have eqn := congrArg ρ (m.annihilate i j)
    simp only [dual,map_add,map_sum,map_mul,ρ.commutes,map_zero] at eqn
    exact eqn
  minor L I i j := by rw [← map_mul,← map_mul,m.minor L I i j]
  mixed L I i j := by rw [← map_mul,← map_mul,m.mixed L I i j]

/-- Pushforward to the closure with respect to the radial scale. -/
abbrev saturated (m : SegreFamily q R) : SegreFamily q (Closure m.g) :=
  m.push (toClosure m.g)

theorem saturated_regular (m : SegreFamily q R) : RegularAt m.saturated.g :=
  cancel_radial m.g

/-- Time matrix specialized at zero in the base parameter. -/
abbrev zeroSlots (m : SegreFamily q R) (i j : G) : Fibre m.s :=
  specialize m.s (m.F i j)

theorem equal_diagonal (m : SegreFamily q R) (i : G) :
    m.zeroSlots i i = specialize m.s m.g := by
  rw [zeroSlots,m.time,map_mul,map_add,map_one,map_mul,parameter_zero,zero_mul,
    add_zero,mul_one]

end SegreFamily
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
