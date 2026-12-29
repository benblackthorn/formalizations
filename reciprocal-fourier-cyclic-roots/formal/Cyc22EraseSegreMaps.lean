module

public import Cyc22EraseSegreLift
public import Cyc22EraseSegreObserve

public section

/- Pass the moving ratio map to the exact special ring and compute
   all entries on that quotient, not merely their scalar values. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.SegreFamily
open scoped BigOperators Classical
open Transfer Transfer.Residue

variable {R T : Type} [CommRing R] [Algebra ℂ R] [CommRing T] [Algebra ℂ T]
variable {q : ℂ} {k : ↥(roster q)} {h w : G → ℂ}
variable {m : SegreFamily q R} {c : Choice q k h w} {v : R}

theorem read_ratio (hv : v * m.F c.L c.I = 1) (i j : G) :
    m.F i j = m.F c.L c.I *
      (algebraMap ℂ R ((gauges c)⁻¹) * m.letters c v (.time i) * m.letters c v (.first j)) := by
  rw [mul_assoc (algebraMap ℂ R ((gauges c)⁻¹)),paired_slot (c := c) hv,
    ← mul_assoc (algebraMap ℂ R ((gauges c)⁻¹)),← mul_assoc,weight_cancel (c := c) hv,one_mul]

theorem gauge_special (hv : v * m.F c.L c.I = 1) (reg : RegularAt m.g)
    (mu : c.μ = m.μ) (nu : c.ν = m.ν) :
    ∃ φ : special c →ₐ[ℂ] Fibre m.s,
      ∀ i j, m.zeroSlots i j = m.zeroSlots c.L c.I * φ (gaugeProduct c i j) := by
  obtain ⟨ψ,read⟩ := moving_map hv reg mu nu
  have es : ψ (base c) = m.s := read .base
  let φ := fibreMap (φ := ψ) (t := base c) (s := m.s) es
  have at_slot (i : Slot) :
      φ (project c (varAt i)) = specialize m.s (m.letters c v i) :=
    (fibreMap_on es (coord c i)).trans (congrArg (specialize m.s) (read i))
  refine ⟨φ,?_⟩
  intro i j
  rw [gaugeProduct,map_mul,map_mul,φ.commutes,at_slot,at_slot]
  have eqn := congrArg (specialize m.s) (read_ratio (c := c) hv i j)
  simp only [map_mul,(specialize m.s).commutes] at eqn
  exact eqn

theorem chart_maps {ρ : R →ₐ[ℂ] T} (loc : Principal ρ (m.F c.L c.I))
    (reg : RegularAt m.g) (mu : c.μ = m.μ) (nu : c.ν = m.ν) :
    Principal (specialArrow ρ m.s) (m.zeroSlots c.L c.I) ∧
      ∃ φ : special c →ₐ[ℂ] Fibre (ρ m.s),
        OverlapRows c m.zeroSlots (specialArrow ρ m.s) φ := by
  obtain ⟨z,hz⟩ := loc.unit
  have unit : z * (m.push ρ).F c.L c.I = 1 := hz
  obtain ⟨φ,eqn⟩ := gauge_special (m := m.push ρ) (c := c) unit (principal_regular loc reg) mu nu
  refine ⟨principal_special loc m.s,φ,?_⟩
  intro i j
  rw [zeroSlots,zeroSlots,restrict_on,restrict_on]
  exact eqn i j

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.SegreFamily
end
