module

public import RFT31CyclicStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.LaurentImages

open CyclicFibre

/-- Complex word on the cyclic time group of order 26. -/
abbrev Row := Time → ℂ
/-- Ordered pair of complex words. -/
abbrev Point := Bool → Row
/-- Pair of complex words varying with a complex parameter. -/
abbrev Presentation := ℂ → Point

/-- The two shores always use the same time unit. -/
structure Frame where
  /-- Common unit multiplier of time. -/
  time : Timeˣ
  /-- Whether to exchange the two strands. -/
  swap : Bool
  /-- Which strands to read in reverse. -/
  rev : Bool → Bool
  /-- Time offset for each strand. -/
  shift : Bool → Time

/-- These are actions to which the conclusions extend, not a claim
about a complete description of the historical orbit comparison. -/
structure Turn where
  /-- Scalar multiplying the transformed parameter. -/
  a : ℂ
  twelfth : a ^ 12 = 1
  /-- Whether to invert the parameter before scaling. -/
  reflect : Bool

/-- Scale the parameter after optional inversion. -/
noncomputable abbrev turn (p : Turn) (t : ℂ) :=
  p.a * (if p.reflect then t⁻¹ else t)

/-- Reversal is paired with inversion. Divide by the new first coordinate. -/
noncomputable abbrev sample (r : Timeˣ) (s : Time) (e : Bool) (x : Row) (j : Time) : ℂ :=
  if e then x s / x (s - (r : Time) * j) else x (s + (r : Time) * j) / x s

/-- Read the pair after the specified swap, shifts, time scaling and reversals. -/
noncomputable abbrev view (g : Frame) (X : Point) : Point :=
  fun b => sample g.time (g.shift b) (g.rev b) (X (toggle g.swap b))

/-- Reciprocal Fourier profile of a single complex word. -/
noncomputable abbrev weights (ω : ℂ) (x : Row) :=
  BoundaryFibre.profile (forward ω) (backward ω) x

/-- Both rows are normalized torsion partners with finite torsion partner sets. -/
@[expose] def torsionEnds (X : Point) : Prop :=
  ∀ b : Bool, X b 0 = 1 ∧ (∀ j, IsOfFinOrder (X b j)) ∧
    X (!b) ∈ torsionMates (X b) ∧ (torsionMates (X b)).Finite

/-- Both normalized partner sets are finite and identified by the corresponding fibres. -/
@[expose] def fullEnds (ω : ℂ) (X : Point) : Prop :=
  ∀ b : Bool, X b 0 = 1 ∧ X (!b) ∈ mates (X b) ∧ full ω (weights ω (X (!b))) ∧
    (∀ z, z ∈ mates (X b) ↔ unitRow z ∧ z ∈ actual ω (weights ω (X (!b)))) ∧
    (mates (X b)).Finite ∧ (torsionMates (X b)).Finite

/-- The exception t^12=1 belongs to the parameter, not the index. -/
@[expose] def atPresentation (F : Presentation) (ω : ℂ) : Prop :=
  (∀ t : ℂ, IsOfFinOrder t → torsionEnds (F t) ∧ (t ^ 12 ≠ 1 → fullEnds ω (F t))) ∧
  (∃ E : Set ℂ, E.Finite ∧ ∀ t : ℂ, ‖t‖ = 1 → t ∉ E → fullEnds ω (F t))

/-- A sufficient comparison on all unit parameters, not merely a match
on a finite sample of points. -/
@[expose] def tracked (F G : Presentation) : Prop :=
  ∃ p : Turn, ∀ t : ℂ, ‖t‖ = 1 → ∃ g : Frame, G t = view g (F (turn p t))

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.LaurentImages
