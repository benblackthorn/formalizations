module

public import RFT31RosterStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

/-- A scalar coordinate in a dephased signed chart. -/
@[expose] def monomial (n : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ (c : ℂ) (e : ℤ), c ^ n = 1 ∧ -2 ≤ e ∧ e ≤ 2 ∧
    ∀ t : ℂ, ‖t‖ = 1 → f t = c * t ^ e

/-- Pairwise time ratios keep width two even after moving the origin.
No relation between the two height offsets is imposed. -/
@[expose] def short (F : Presentation) : Prop :=
  (∀ t : ℂ, ‖t‖ = 1 → ∀ b : Bool, F t b 0 = 1) ∧
    ∀ (b : Bool) (i j : Time), monomial 6 (fun t => F t b i / F t b j)

/-- Scale a parameter after optional reflection by inversion. -/
noncomputable abbrev twist (a : ℂ) (r : Bool) (t : ℂ) :=
  a * (if r then t⁻¹ else t)

/-- This comparison allows an arbitrary fixed rotation or reflection.
The physical frame can depend on t. It is not a comparison of point sets. -/
@[expose] def rotating (F G : Presentation) (a : ℂ) (r : Bool) : Prop :=
  ‖a‖ = 1 ∧ ∀ t : ℂ, ‖t‖ = 1 → ∃ g : Frame, G t = view g (F (twist a r t))

/-- The presentation is constant on the unit circle. -/
@[expose] def still (F : Presentation) : Prop :=
  ∀ t : ℂ, ‖t‖ = 1 → F t = F 1

/-- Agreement at one parameter after a turn and a frame change. -/
@[expose] def oneRead (z : ℂ) (F G : Presentation) : Prop :=
  ∃ (p : Turn) (g : Frame), G z = view g (F (turn p z))

/-- No change of the two ordered shores, shared time or parameter
orientation is allowed between sample and conclusion. -/
@[expose] def fixed (F G : Presentation) (p : Turn) (g : Frame) : Prop :=
  ∀ t : ℂ, ‖t‖ = 1 → G t = view g (F (turn p t))

/-- Input type if the actual target representatives are given in signed charts.
Their individual shape is checked; no paired test on them is assumed. -/
structure SignedData where
  /-- Chosen complex number for the starting cube-root colours. -/
  third : ℂ
  /-- Six additional pairs in colour and height form. -/
  extra : Fin 6 → Further.Raw
  /-- Raw colour and height data for each target. -/
  label : Target → Further.Raw
  /-- Designated opposite target among the eighteen labels. -/
  opposite : Target

/-- Lists obtained from the supplied colour and height data. -/
noncomputable abbrev asList (B : SignedData) : Lists :=
  ⟨B.third,B.extra,fun j => Further.source (B.label j),B.opposite⟩

/-- Sixth-root colours with heights in an interval of width two per strand. -/
@[expose] def shape (P : Further.Raw) : Prop :=
  (∀ (b : Bool) (j : Time), P.color b j ^ 6 = 1) ∧
    ∀ b, interval (P.height b) (P.base b) 2

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth
