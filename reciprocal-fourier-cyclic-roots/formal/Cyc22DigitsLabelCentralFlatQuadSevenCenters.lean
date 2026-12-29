module

public import Cyc22DigitsLabelCentralFlatQuadSevenRawJets
public import Cyc22DigitsLabelCentralFlatQuadSevenSixth
public import Mathlib.Algebra.BigOperators.Fin

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

open Sixth

/-- The sum and center of an *ordered* four-slot word. Repeated
labels are kept until their determinant vanishes. -/
abbrev mass (x : Row F) := ∑ i, x i
/-- Mean of the four entries of a row. -/
abbrev mean (x : Row F) := mass x / 4
/-- Row obtained by subtracting the mean from every entry. -/
abbrev centered (x : Row F) : Row F := fun i => x i - mean x

/-- Second and third power sums together with the product of a row. -/
abbrev moments (x : Row F) : Triple :=
  ⟨∑ i, (x i)^2, ∑ i, (x i)^3, ∏ i, x i⟩

/-- Moment triple of the centered four-entry row. -/
abbrev datum (x : Row F) := moments (centered x)

theorem centered_mass (x : Row F) : mass (centered x) = 0 := by
  have h : (4 : F) ≠ 0 := by decide
  unfold mass centered
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mean,mass]
  rw [show ((4 : ℕ) : F) = 4 by norm_num,mul_comm (4:F) _,div_mul_cancel₀ _ h,sub_self]

theorem mass_neg (x : Row F) : mass (-x) = -mass x := by
  simp only [mass,Pi.neg_apply,Finset.sum_neg_distrib]

theorem mean_neg (x : Row F) : mean (-x) = -mean x := by
  rw [mean,mass_neg,neg_div,mean]

theorem centered_neg (x : Row F) : centered (-x) = -centered x := by
  funext i
  simp only [centered,Pi.neg_apply,mean_neg]
  ring

theorem datum_neg (x : Row F) : datum (-x) = (datum x).reverse := by
  rw [datum,centered_neg,datum]
  simp only [moments,Triple.reverse,Fin.sum_univ_four,Fin.prod_univ_four,Pi.neg_apply]
  congr 1 <;> ring

variable {x : Row F} {Y : Keys}

theorem Indexed.mass_eq (h : Indexed x Y) (hy : Y.card = 4) :
    mass x = Low.total Y := by
  rw [mass,Low.total,← h,Finset.sum_image (h.inj hy)]

theorem Indexed.mean_eq (h : Indexed x Y) (hy : Y.card = 4) :
    mean x = average Y := by
  rw [mean,h.mass_eq hy,average,hy,Low.total]
  norm_num

theorem Indexed.datum_eq (h : Indexed x Y) (hy : Y.card = 4) :
    datum x = dataAt Y := by
  have hs (i : ℕ) : (∑ j, centered x j ^ i) = ∑ z ∈ Y, (z-average Y)^i := by
    unfold centered
    rw [h.mean_eq hy,← h,Finset.sum_image (h.inj hy)]
  have hp : (∏ j, centered x j) = ∏ z ∈ Y, (z-average Y) := by
    unfold centered
    rw [h.mean_eq hy,← h,Finset.prod_image (h.inj hy)]
  rw [datum,moments,hs,hs,hp,dataAt]

/-- Translate a quartet only after fixing its label order. -/
abbrev translate (y : Quartet) : Quartet :=
  (y.1 - mean (slots y),fun i => y.2 i - mean (slots y))

theorem translate_slots (y : Quartet) :
    slots (translate y) = centered (slots y) := by
  funext i
  fin_cases i <;> rfl

theorem translate_ok {y : Quartet} (hy : Separated y) : Separated (translate y) := by
  simpa [Separated,translate,Sites,Clean] using hy

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
