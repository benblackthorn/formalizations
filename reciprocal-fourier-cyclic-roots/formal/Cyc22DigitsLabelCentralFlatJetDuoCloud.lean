module

public import Cyc22DigitsLabelCentralFlatJetDuoSlopeGate

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

/-- A three-site candidate is retained only after reading
the actual mass and second moment on those same sites. -/
abbrev steady (z : Fin 4) (h k : F) (N : Keys) :=
  z = 0 ∧ h = 6 ∧ k = 8 ∧ N = {0,2,9}

/-- Restriction of every silent three-key core at the unit pair to the steady case. -/
abbrev Limited (z : Fin 4) (h k : F) :=
  ∀ N : Keys, Duo 1 (-1) h k N → N.card = 3 →
    (core z 1 (-1) h k N).Silent → steady z h k N

/-- Determinant, cardinality and moment alternatives for the candidate slope cell. -/
abbrev screen (z : Fin 4) (h k : F) (g : Slope) (e : F) :=
  let C := g.cell h k e
  g.det = 0 ∨ C.card ≠ 3 ∨ raw C h k 0 ≠ 0 ∨ raw C h k 2 ≠ g.beta*raw C h k 1 ∨
    steady z h k C

/-- Agreement of the three computed slope entries with the recorded parameters. -/
abbrev recorded (z : Fin 4) (h k beta gamma delta : F) :=
  (rise z h k).beta = beta ∧ (rise z h k).gamma = gamma ∧
  (rise z h k).delta = delta

theorem read_record {z : Fin 4} {beta gamma delta : F}
    (hr : recorded z h k beta gamma delta) : rise z h k = ⟨beta,gamma,delta⟩ := by
  rw [← hr.1,← hr.2.1,← hr.2.2]

/-- The second premise contains only a fixed tuple of
field constants, not the physical masks. -/
theorem checked {z : Fin 4} {h k : F} (beta gamma delta : F)
    (hr : recorded z h k beta gamma delta)
    (ht : ∀ n : Fin 11, screen z h k ⟨beta,gamma,delta⟩ (n.val : F)) :
    Limited z h k := by
  intro N m hc he
  obtain ⟨_,hd,hf,h₀,h₂⟩ := slope_gate m hc he
  let e : F := ∑ x ∈ N, x
  have hp := ht ⟨e.val,ZMod.val_lt e⟩
  change screen z h k ⟨beta,gamma,delta⟩ (e.val : F) at hp
  rw [ZMod.natCast_zmod_val,← read_record hr] at hp
  change (rise z h k).cell h k e = N at hf
  simp only [screen,hf] at hp
  exact (((hp.resolve_left hd).resolve_left (not_not.mpr hc)).resolve_left
    (not_not.mpr h₀)).resolve_left (not_not.mpr h₂)

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
