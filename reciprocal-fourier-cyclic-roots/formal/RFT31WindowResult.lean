module

public import RFT31WindowConductor
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Fintype.Powerset

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.ShortWindow

variable {ω : ℂ} {V : Chart 26}

/-- Nonempty proper frequency mask paired with a positive target below 26. -/
abbrev Test := {p : Finset (ZMod 26) × Fin 26 //
  p.1.Nonempty ∧ p.1 ≠ Finset.univ ∧ 0 < p.2.val}

/-- Nonzero parameters attaining the selected target on the mask. -/
@[expose] def level (V : Chart 26) (ω : ℂ) (i : Test) : Set ℂ :=
  {z | z ≠ 0 ∧ amount V ω i.val.1 z = ((26 : ℕ) : ℂ) * (i.val.2.val : ℂ)}

theorem perSample (hc : checked V ω) (i : Test) :
    checkedLevel (amount V ω i.val.1) (((26 : ℕ) : ℂ) * (i.val.2.val : ℂ)) :=
  fun z hz hn => hc z hz hn i.val.1 i.property.1 i.property.2.1
    i.val.2.val i.property.2.2 i.val.2.isLt

theorem perLevel (hv : narrow 0 2 V) (hc : checked V ω) (i : Test) :
    (level V ω i).Finite := by
  obtain ⟨ξ,hξ,he⟩ := thirteen (perSample hc i)
  exact Finite29.AnchorSlot.finite_level (bandAmount hv ω i.val.1) hξ he

/-- Only the individual labelled subtotal checks in the three-group
window enter this reduction. -/
theorem finiteWindow : finiteReduction := by
  intro V ω hv hw hc
  constructor
  · intro z hz hn S hS hU r hr hl
    let i : Test := ⟨(S,⟨r,hl⟩),hS,hU,hr⟩
    exact noTorsionLevel hv hw (perSample hc i) hz hn
  · refine ⟨⋃ i : Test, level V ω i,Set.finite_iUnion (perLevel hv hc),?_⟩
    intro z hz hn S hS hU r hr hl he
    let i : Test := ⟨(S,⟨r,hl⟩),hS,hU,hr⟩
    exact hn (Set.mem_iUnion.mpr ⟨i,hz,he⟩)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.ShortWindow
