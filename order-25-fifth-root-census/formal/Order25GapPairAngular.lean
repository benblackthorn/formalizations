module

public import Order25GapPairLiteralStatement
public import Order25GapPairCharpoly
import Order25LinesEntries

public section

/- The witness and its zero-phase mate have equal angular characteristic polynomials at every
nonzero embedding index. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected

open LegendrePairs.Order25.Lines (tone tone_sub tone_add)
open Spectral (Grid kernel)
open scoped ComplexConjugate

export LegendrePairs.Order25.FifthCensus.GapData (EMatrix PhaseTable)

/-- The angular matrix for character χ with scaled rectangle exponents and normalization 1/25. -/
def angular (χ : F → ℂ) (A : EMatrix) (w : Fˣ) : Matrix Grid Grid ℂ :=
  Matrix.of fun x y => (25 : ℂ)⁻¹ * χ
    ((w : F) * (A x.1 y.2 + A y.1 x.2 - A x.1 x.2 - A y.1 y.2))

export LegendrePairs.Order25.FifthCensus.GapData (specialLabel chart witness mate)

theorem positive_angle (A : EMatrix) (w : Fˣ) :
    angular phase A w = GapData.angular A w := by rfl

theorem witness_slots : digit true = witness := by
  funext i j
  change i.2*j.1 + j.2*port j.1 i.1 + 1*offset i.1 j.1 =
    i.2*j.1 + port j.1 i.1*j.2 + offset i.1 j.1
  ring

theorem mate_slots : digit false = mate := by
  funext i j
  change i.2*j.1 + j.2*port j.1 i.1 + 0*offset i.1 j.1 =
    i.2*j.1 + port j.1 i.1*j.2 + 0
  ring

theorem on_slots (b : Bool) (w : Fˣ) :
    angular phase (digit b) w = kernel b w.val := by
  apply Matrix.ext
  intro x y
  let D := digit b
  change (25:ℂ)⁻¹ * tone (w.val *
    (D x.1 y.2 + D y.1 x.2 - D x.1 x.2 - D y.1 y.2)) =
    tone (w.val * D x.1 y.2) * tone (w.val * D y.1 x.2) *
      conj (tone (w.val * D x.1 x.2) * tone (w.val * D y.1 y.2)) / 25
  have angle : w.val * (D x.1 y.2 + D y.1 x.2 - D x.1 x.2 - D y.1 y.2) =
      (w.val * D x.1 y.2 + w.val * D y.1 x.2) -
      (w.val * D x.1 x.2 + w.val * D y.1 y.2) := by ring
  rw [angle,tone_sub,tone_add,tone_add,div_eq_mul_inv]
  exact mul_comm _ _

theorem named_match (w : Fˣ) :
    (angular phase witness w).charpoly = (angular phase mate w).charpoly := by
  rw [← witness_slots,← mate_slots,on_slots,on_slots]
  have nonzero : (1 : F) ≠ 0 := by decide
  let : Nontrivial F := ⟨1,0,nonzero⟩
  exact Spectral.matched w.val w.ne_zero

/-- No proposed chart or rank is an input. The remaining scalar comparison
    must concern the actual imported phase on all five residues. -/
theorem spectra_at_phase (χ : F → ℂ) (e : ∀ d, χ d = phase d) (w : Fˣ) :
    (angular χ witness w).charpoly = (angular χ mate w).charpoly := by
  rw [show χ = phase from funext e]
  exact named_match w

end LegendrePairs.Order25.FifthCensus.GapPair.Projected
end
