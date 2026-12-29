module

public import Cyc22PaleyBandSevenSingleCarrier

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

open SixField

/-- Quadratic coefficient of the indexed frame polynomial. -/
abbrev aa (i : Index) := qa (panel (frameType i))
/-- Linear coefficient of the indexed frame polynomial. -/
abbrev bb (i : Index) := qb (panel (frameType i))
/-- Constant coefficient of the indexed frame polynomial. -/
abbrev cc (i : Index) := qc (panel (frameType i))
/-- Moments of the key set weighted by the indexed frame coefficients. -/
abbrev weigh (i : Index) (N : Keys) := mu (aa i) (bb i) (cc i) N

variable {q : C22ProjectiveRoot} {i : Index} {N K : Keys}

theorem holes_weight (i : Index) (x : F) :
    weight (aa i) (bb i) (cc i) x = 0 ↔ x ∈ holes i :=
  panel_root (frameType i) x

theorem Carrier.on_small (h : Carrier i K N) :
    ∀ x ∈ N, weight (aa i) (bb i) (cc i) x ≠ 0 :=
  fun x hx he => Finset.disjoint_left.mp h.apart ((holes_weight i x).mp he) hx

theorem on_holes (i : Index) :
    ∀ x ∈ holes i, weight (aa i) (bb i) (cc i) x = 0 :=
  fun x => (holes_weight i x).mpr

/-- Key sets that are a full signed fifth-power level. -/
abbrev Half (K : Keys) : Prop :=
  ∃ e : F, e^2 = 1 ∧ ∀ x : F, x ∈ K ↔ x^5 = e

/-- Key sets whose complement is a nonzero dilation of the fan. -/
abbrev Offset (K : Keys) : Prop :=
  ∃ s : F, s ≠ 0 ∧ Kᶜ = fan.image (fun x => s*x)

theorem carrier_split (g : Carrier i K N) (c : Circuit q K (holes i) N) :
    weigh i N 0 = 0 ∧ (Half K ∨ (weigh i N 1 = 0 ∧ Offset K)) := by
  obtain ⟨p,rfl⟩ := list_keys g.five
  obtain ⟨h₀,h⟩ := circuit_forms g.five g.nz (panel (frameType i)).card c
    (on_holes i) (panel_signature (frameType i)) g.small g.on_small
  refine ⟨h₀,?_⟩
  rcases h with ⟨_,he,hs⟩|⟨h₁,hp,hf⟩
  · exact .inl ⟨p.sym5 id,he,hs⟩
  · exact .inr ⟨h₁,p.sym1 id,hp,hf⟩

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
