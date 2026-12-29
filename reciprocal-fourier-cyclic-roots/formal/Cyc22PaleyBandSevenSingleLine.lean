module

public import RFT31P26LagCertificate
public import Cyc22PaleyBandSevenSingleProgression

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

/-- Integer pair encoding a linear expression in one parameter. -/
abbrev Letter := @Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P26Certificate.Coefficient
/-- Sequence of integer coefficient pairs indexed by natural numbers. -/
abbrev Tape := ℕ → Letter
/-- Complex evaluation of the linear expression encoded by a pair. -/
@[expose] def speak (a : ℂ) (u : Letter) := (u.1 : ℂ) + (u.2 : ℂ)*a
/-- Evaluation of the coefficient pair at a given tape position. -/
@[expose] def readAt (s : Tape) (a : ℂ) (j : ℕ) := speak a (s j)

/-- The error is certified identically in a, before evaluating it
at either quadratic period. Only the two shifted slopes contribute
to the quadratic term. -/
abbrev Certified (s : Tape) : Prop :=
  ∀ j : ℕ, j < 6 → ∀ a : ℂ,
    readAt s a (j+5) -
      (a*readAt s a (j+4)+readAt s a (j+3)-readAt s a (j+2)+
        (1+a)*readAt s a (j+1)+readAt s a j) =
    (-((s (j+4)).2 : ℂ)-((s (j+1)).2 : ℂ))*(a^2+a+3)

theorem line_lives (q : C22ProjectiveRoot) {K : Keys} (h : Half K)
    (hk : K.card = 5) (r : F) {s : Tape} (hs : Certified s) :
    ∃ A : Signal, Within K A ∧ ∀ n : ℕ, n < 11 →
      SequenceAt q A r n = readAt s (gauss q K) n := by
  obtain ⟨k,hk'⟩ := Finset.card_pos.mp (show 0 < K.card by omega)
  have ha : gauss q K ^ 2 + gauss q K + 3 = 0 := (gauss_laws q h hk').1
  refine interpolate_line q h hk r _ ?_
  intro j hj
  apply sub_eq_zero.mp
  rw [hs j hj,ha,mul_zero]

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
