module

public import RFT31PeelStatement
public import RFT31IncidenceStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Amplitude

open CongruenceTorus CongruenceTorus.Indexed

variable {n : ℕ} [NeZero n]

/-- Sum of all letters of the word. -/
noncomputable abbrev ordinary (v : ZMod n → ℂ) : ℂ := ∑ j, v j

/-- Sum of the letters with alternating signs. -/
noncomputable abbrev alternating (v : ZMod n → ℂ) : ℂ :=
  ∑ j : ZMod n, (-1 : ℂ) ^ j.val * v j

/-- Time residue represented by half the length rounded down. -/
noncomputable abbrev middle (n : ℕ) : ZMod n := ((n / 2 : ℕ) : ZMod n)

/-- Alternating amplitude equals the ordinary amplitude times the specified factor up to sign. -/
@[expose] def ratio (a : ℕ) (v : ZMod n → ℂ) (u : ℂ) : Prop :=
  alternating v = (u-u^2)^a * ordinary v ∨
  alternating v = -((u-u^2)^a * ordinary v)

/-- Sums of the original labelled row; sign chosen separately for each shore. -/
@[expose] def conclusion (s a : ℕ) (v : ZMod n → ℂ) (u : ℂ) : Prop :=
  (∃ z : ℂ, z ^ (3 ^ (s+1)) = 1 ∧ ordinary v = -z) ∧
  ratio a v u ∧ mass (ordinary v) = 1 ∧ mass (alternating v) = 3 ^ a

/-- Amplitude conclusions for both torsion partners at lengths one below a power of three. -/
@[expose] def amplitudeLaw : Prop :=
  ∀ (m : ℕ) [NeZero m] (s a : ℕ) (v x : ZMod m → ℂ) (u : ℂ),
    0 < a → m + 1 = 3 ^ a → IsPrimitiveRoot u 3 →
    fixedOrder v (3 ^ (s+1)) → fixedOrder x (3 ^ (s+1)) → mating v x →
      conclusion s a v u ∧ conclusion s a x u

/-- The two particular labelled frequencies, not a profile average. -/
@[expose] def anchors (ω : ℂ) (v : ZMod n → ℂ) : Prop :=
  profile ω v 0 = 1 ∧ profile ω v (middle n) = (n : ℂ) + 1

/-- Fourier anchor conditions for torsion pairs at lengths one below a power of three. -/
@[expose] def anchorLaw : Prop :=
  ∀ (m : ℕ) [NeZero m] (s a : ℕ) (v x : ZMod m → ℂ) (ω : ℂ),
    0 < a → m + 1 = 3 ^ a → IsPrimitiveRoot ω m →
    fixedOrder v (3 ^ (s+1)) → fixedOrder x (3 ^ (s+1)) → mating v x →
      anchors ω v ∧ anchors ω x

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Amplitude
