module

public import Cyc22PaleyEightNoSpareThreeForms

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
  renaming mount → band

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace ThreeCut

open FiveCut FourCut

open SevenOne.Balanced

theorem reindex_row (k : Chart) : sendKeys k.row R = band k.m k.a R := by
  ext t
  simp only [sendKeys,Finset.mem_image,band_mem,Chart.row_at]

theorem reflect_band (y a : F) : band y a backwards = band y (-a) R := by
  have h : backwards = R.image (fun x => -x) := by decide
  rw [h]
  simp only [band,Finset.image_image,Function.comp_def,neg_mul,mul_neg]

theorem reindex_back (k : Chart) :
    sendKeys k.row backwards = band k.m (-k.a) R := by
  rw [← reflect_band]
  ext t
  simp only [sendKeys,Finset.mem_image,band_mem,Chart.row_at]

theorem reindex_frequency (k : Chart) (l : F) (S : Keys) :
    sendKeys k.col (band 0 l S) = band k.u (l/k.a) S := by
  rw [sendKeys,band,Finset.image_image,band]
  congr 1
  funext x
  rw [Function.comp_apply,k.col_at,zero_add]
  ring

variable {X Y C D : Keys}

theorem ordered_rows (k : Chart)
    (h : Order (pullKeys k.row X) (pullKeys k.row Y)) :
    ∃ r : F, r ≠ 0 ∧ X = band k.m r R ∧ Y = band k.m (-r) R := by
  rcases h with ⟨i,j⟩ | ⟨i,j⟩
  · refine ⟨k.a,k.unit,?_,?_⟩
    · rw [← reindex_row k,← i,send_pull]
    rw [← reindex_back k,← j,send_pull]
  refine ⟨-k.a,neg_ne_zero.mpr k.unit,?_,?_⟩
  · rw [← reindex_back k,← i,send_pull]
  rw [neg_neg,← reindex_row k,← j,send_pull]

theorem recover {q : C22ProjectiveRoot} (f : Panels X Y C D) (h : Holds q X Y C D) :
    ∃ y r z l : F, r ≠ 0 ∧ l ≠ 0 ∧ X = band y r R ∧ Y = band y (-r) R ∧
      C = band z l W ∧ D = band z l T := by
  obtain ⟨k,g⟩ := f.normalize
  obtain ⟨o,l,n,a,b⟩ := shape_only g (k.holds_iff.mpr h)
  obtain ⟨r,hr,i,j⟩ := ordered_rows k o
  refine ⟨k.m,r,k.u,l/k.a,hr,div_ne_zero n k.unit,i,j,?_,?_⟩
  · rw [← reindex_frequency k l,← a,send_pull]
  rw [← reindex_frequency k l,← b,send_pull]

end ThreeCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
