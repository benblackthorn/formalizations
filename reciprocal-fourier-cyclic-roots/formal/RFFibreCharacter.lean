module

public import RFFibreMatch

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre

open MvPolynomial Compactness
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
open Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

attribute [local instance] prime_at_char

variable {ι : Type*} (F : ι → MvPolynomial ι ℂ)

open Koszul

theorem row_ideal (q : solutions F) :
    rowsIn (PointLoc q.val) F =
      (relations F).map (algebraMap (MvPolynomial ι ℂ) (PointLoc q.val)) := by
  simp only [rowsIn, relations, Ideal.map_span, ← Set.range_comp, Function.comp_def]

theorem localization (q : solutions F) :
    ∃ E : PointFactor F q.val ≃ₐ[ℂ] AtCharacter (atSolution F q),
      ∀ g : MvPolynomial ι ℂ, E (localClass F q.val g) = germ (atSolution F q) (cls F g) := by
  let Q := (charPoint (atSolution F q)).asIdeal
  let : Q.IsPrime := (charPoint (atSolution F q)).isPrime
  have he : (prepoint (relations F) Q).primeCompl =
      (charPoint (aeval (R := ℂ) q.val)).asIdeal.primeCompl := by
    ext f
    change atSolution F q (cls F f) ≠ 0 ↔ eval q.val f ≠ 0
    rw [atSolution_cls]
  let : IsLocalization (prepoint (relations F) Q).primeCompl (PointLoc q.val) := by
    rw [he]
    infer_instance
  exact local_quotient (k := ℂ) (relations F) Q _ (row_ideal F q)

end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Fibre
