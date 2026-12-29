module

public import BHP3ListedSeparate
public import BHP3ListedProfile

public section

/- The same two triples occur in every claim below. The weighted
factorization concerns the characteristic polynomial of the matrix;
no eigenvector or diagonalizability conclusion is assumed or made. -/
namespace BHP3Rect.Spectrum.Listed
open Polynomial BHP3CRT.Cubic BHP3CRT.Cubic.Quintic BHP3CRT.Rotations

/-- Spectral label of the unit eigenvalue on row and column phase directions. -/
@[expose] def gauge : Point := .inl (.inl false)

theorem labels {z : ℂ} (hz : IsPrimitiveRoot z 5)
    {R S : Label → ℂ} (hr : Generic z (rowOf R)) (hw : Generic (z^2) (rowOf S))
    (law : RelationLaw R S) :
    Function.Injective (value z (rowOf R) (rowOf S)) := by
  obtain ⟨hin,hout⟩ := directions hz law (entries hz.pow_eq_one hr)
    (entries (fifth_power hz.pow_eq_one 2) hw)
  have apart (a : Static) (j : Dir × Bool) :
      stable z a ≠ moving z (rowOf R) (rowOf S) j.1 j.2 := by
    intro h
    apply hout j
    rw [← h, stable_ten hz.pow_eq_one]
  rintro (a|i) (b|j) h
  · exact congrArg Sum.inl (stable_inj hz h)
  · exact (apart a j h).elim
  · exact (apart b i h.symm).elim
  · exact congrArg Sum.inr (hin h)

theorem separated (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) :
    ∃ R S : Label → ℂ, tripleAt ζ R ∧ tripleAt (ζ^2) S ∧ RelationLaw R S ∧
      Function.Injective (value ζ (rowOf R) (rowOf S)) ∧
      (∀ i, value ζ (rowOf R) (rowOf S) i = 1 ↔ i = gauge) ∧
      (literal (Integral.powers ζ hζ.pow_eq_one) (10 : ℂ)⁻¹ 1).charpoly =
        ∏ i, ((X : ℂ[X]) - C (value ζ (rowOf R) (rowOf S) i))^weight i := by
  obtain ⟨R,S,hR,hS,law,_hten,_heq⟩ := complex_relations ζ hζ
  have hr := of_triple hR
  have hw := of_triple hS
  have h := labels hζ hr hw law
  refine ⟨R,S,hR,hS,law,h,?_,production hζ hr hw⟩
  intro i
  constructor
  · exact fun e => h (show value ζ (rowOf R) (rowOf S) i =
        value ζ (rowOf R) (rowOf S) gauge from e)
  · rintro rfl
    rfl

end BHP3Rect.Spectrum.Listed
