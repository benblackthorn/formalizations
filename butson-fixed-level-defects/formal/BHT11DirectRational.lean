module

public import BHT11DirectGround
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import BHT11DirectExtension
import BHT11DirectPowers
import BHT1RationalCyclotomic

public section

noncomputable section
namespace BHT11Direct.Ground
open scoped Classical
open BHT11Levels (Axis)
open BHT11Direct.Sectors
open scoped ComplexConjugate

variable {q p r : ℕ} {ζ η : ℂ} [NeZero q] [NeZero p]

/-- Rational rows on the same array pass every unit-power equation. -/
theorem rational_entry (hq : 0 < q) (hz : IsPrimitiveRoot ζ q)
    (ht : ∀ i j, H q p r ζ η i j ^ q = 1)
    (X : ↥(kernel (Rat.castHom ℂ) (H q p r ζ η))) :
    (Matrix.of fun i j => Rat.castHom ℂ (X.val i j)) ∈ Every q p r ζ η := by
  intro u _ i t h
  let A := H q p r ζ η
  have ha (j : Axis q p r) : (A i j * conj (A t j))^q = 1 := by
    unfold A
    rw [mul_pow,← map_pow,ht,ht,map_one,mul_one]
  have e := BHT1Rational.coefficients hq hz
    (fun j => A i j * conj (A t j)) (fun j => X.val i j - X.val t j)
    ha (u : ZMod q).val (ZMod.val_coe_unit_coprime u)
  have orig := X.property i t h
  unfold test at orig
  have powered := e.mp (by simpa only [A,map_sub] using orig)
  simpa only [response,summand,A,Matrix.of_apply,mul_pow,map_pow,map_sub] using powered

theorem rational_dim (χ : Characters q p ζ η) (ρ : ZMod q →+* ZMod p)
    (hq : 0 < q) (hz : IsPrimitiveRoot ζ q) (qzero : (q : ZMod q) = 0) (r : ℕ) :
    BHT11Amplify.rational (H q p r ζ η) ≤ Module.finrank ℂ ↥(Every q p r ζ η) := by
  unfold BHT11Amplify.rational
  rw [literal]
  exact extend_rank _ _ (fun X => ⟨_,rational_entry hq hz (powers χ ρ qzero r) X⟩)
    (fun _ _ _ => rfl)

end BHT11Direct.Ground
