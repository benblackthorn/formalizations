module

public import RFT31AmplitudeStatement

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed ThreePower ThreePower.Amplitude
open scoped Classical

variable {n : ℕ} [NeZero n] {K : Subfield ℂ} {ω : ℂ} {B : ZMod n → ℂ}
variable {A x v : ZMod n → ℂ}

/-- Nonzero time entries. The same operation on the transform is
the Fourier support, without counting repeated powers only once. -/
noncomputable abbrev occupied (v : ZMod n → ℂ) :=
  (Finset.univ : Finset (ZMod n)).filter (fun j => v j ≠ 0)

/-- Support of the Fourier transform of the word. -/
noncomputable abbrev tones (ω : ℂ) (v : ZMod n → ℂ) := occupied (transform ω v)

/-- Primitive frequency labels modulo fourteen. -/
abbrev prim14 : Finset (ZMod 14) := {1,3,5,9,11,13}
/-- Primitive frequency labels modulo twenty. -/
abbrev prim20 : Finset (ZMod 20) := {1,3,7,9,11,13,17,19}

/-- A nonempty height block missing the component of frequency zero.
The actual equal profile is not replaced by a permutation of its values. -/
structure Excursion (ω : ℂ) (B x v : ZMod n → ℂ) (P : Finset (ZMod n)) : Prop where
  original : torsion x
  spectrum : profile ω x = profile ω B
  letters : ∀ j, v j = 0 ∨ v j = x j
  inhabited : (occupied v).Nonempty
  confined : tones ω v ⊆ P
  reading : ∀ k ∈ tones ω v, transform ω x k = transform ω v k

/-- The complement of P is in the zero component. No assertion that
the remaining graph is connected, or that its support is all of P. -/
@[expose] def core (K : Subfield ℂ) (ω : ℂ) (B : ZMod n → ℂ) (P : Finset (ZMod n)) :=
  ∀ k ∉ P, Relation.EqvGen (edge K (profile ω B)) 0 k

/-- No pair of vectors realizes an excursion for the given profile. -/
@[expose] def stable (ω : ℂ) (B : ZMod n → ℂ) (P : Finset (ZMod n)) :=
  ∀ x v, ¬Excursion ω B x v P

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
