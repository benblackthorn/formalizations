module

public import Cyc22DigitsLabelMaps
import Mathlib.NumberTheory.Cyclotomic.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits

open scoped NumberField
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact

variable {U : Finset (Fin 22)} (V : Finset (Fin 22)) (S : Split (p := 11) U)

/-- Lifted digit matrix over the cyclotomic coefficient algebra. -/
@[expose] def chartTable :=
  Digits.lifted S.a S.b W S.x S.y
    (fun j : ↥V => j.val.val % 11) (fun j => (-1)^(j.val.val % 2))

private theorem map_slots {R R' : Type} [CommRing R] [CommRing R']
    (φ : R →+* R') {w : R} {w' : R'} (hw : φ w = w') :
    (Digits.lifted S.a S.b w S.x S.y (fun j : ↥V => j.val.val % 11)
      (fun j => (-1)^(j.val.val % 2))).map φ =
      Digits.lifted S.a S.b w' S.x S.y (fun j : ↥V => j.val.val % 11)
        (fun j => (-1)^(j.val.val % 2)) := by
  rw [Digits.map_lifted, hw]
  simp only [Function.comp_def, map_pow, map_neg, map_one]

theorem maps (q : C22ProjectiveRoot) :
    let z := (11 : 𝓞 (rootField (q.val^12)))^3
    (∃ A : Digits.Residue z →+* Chart, (table q V S).map A = chartTable V S) ∧
    (∃ B : Chart →+* Digits.Residue z, (chartTable V S).map B = table q V S) := by
  let : IsCyclotomicExtension {11} ℚ ↥(rootField (q.val^12)) :=
    (root11 q).intermediateField_adjoin_isCyclotomicExtension ℚ
  let : NumberField ↥(rootField (q.val^12)) :=
    IsCyclotomicExtension.numberField {11} ℚ ↥(rootField (q.val^12))
  obtain ⟨A,hA⟩ := to_chart (generator_primitive (root11 q))
  obtain ⟨B,hB⟩ := from_chart (generator_primitive (root11 q))
  have hAW : A (Digits.project ((11 : 𝓞 (rootField (q.val^12)))^Digits.digits 5)
      (rootInteger (root11 q))) = W := hA
  have hBW : B W = Digits.project ((11 : 𝓞 (rootField (q.val^12)))^Digits.digits 5)
      (rootInteger (root11 q)) := hB
  refine ⟨⟨A,?_⟩,⟨B,?_⟩⟩
  · exact map_slots V S A hAW
  · exact map_slots V S B hBW

/-- Works on each ordered subdeterminant even before applying
the separate proper-width criterion for complex rank. -/
theorem read_det (q : C22ProjectiveRoot) {d : ℕ}
    (I : Fin d → Fin S.a ⊕ Fin S.b) (J : Fin d → ↥V) :
    ((table q V S).submatrix I J).det = 0 ↔
      ((chartTable V S).submatrix I J).det = 0 := by
  obtain ⟨⟨A,hA⟩,⟨B,hB⟩⟩ := maps V S q
  constructor
  · intro h
    rw [← hA]
    exact (A.map_det_submatrix (table q V S) I J).symm.trans ((congrArg A h).trans (map_zero A))
  · intro h
    rw [← hB]
    exact (B.map_det_submatrix (chartTable V S) I J).symm.trans ((congrArg B h).trans (map_zero B))

theorem read_visible (q : C22ProjectiveRoot) (d : ℕ) :
    Digits.Visible (table q V S) d ↔ Digits.Visible (chartTable V S) d := by
  unfold Digits.Visible
  simp_rw [ne_eq,read_det V S q]

end C22Digits

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
