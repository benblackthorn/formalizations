module

public import BHP3ListedActual

public section

/- All six stationary factors become one at the tenth power. Each
generic direction and its special mate become a single moving lamp. -/
namespace BHP3Rect.Spectrum.Listed
open BHP3CRT.Cubic BHP3CRT.Cubic.Quintic BHP3CRT.Rotations BHT4Rotation

/-- Labels remaining after the tenth power removes all static and partner phases. -/
abbrev Lamps := Unit ⊕ Dir

/-- Read the fixed phase or the specified root slot at a tenth-power label. -/
@[expose] def traceOf : Lamps → Slot
  | .inl _ => .fixed
  | .inr d => slot d

/-- Collapse the static spectrum and identify each moving root with its partner. -/
@[expose] def project : Point → Lamps
  | .inl _ => .inl ()
  | .inr j => .inr j.1

/-- Tenth power of the phase selected from the two labeled triples. -/
@[expose] noncomputable def lamp (R S : Label → ℂ) (i : Lamps) : ℂ :=
  (reading (rowOf R) (rowOf S) (traceOf i))^10

variable {ζ : ℂ} {R S : Label → ℂ}

theorem at_ten (hζ : IsPrimitiveRoot ζ 5) (R S : Label → ℂ) (i : Point) :
    (value ζ (rowOf R) (rowOf S) i)^10 = lamp R S (project i) := by
  rcases i with (a|⟨d,b⟩)
  · exact (stable_ten hζ.pow_eq_one a).trans (one_pow 10).symm
  · exact to_slot hζ.pow_eq_one (rowOf R) (rowOf S) d b

end BHP3Rect.Spectrum.Listed
