module

public import BHInversionWalshStatement
import BHInversionBorderSolution
import BHT10InversionComparison
import BHMainPlantBox
import BHMainPhysicalRanks
import BHAmplificationSolution

public section

noncomputable section

namespace BHInversionWalsh

open BHT10Inversion (seed tone)
open BHT11Amplify (gap rational product hadamard amplification)
open BHMain.Box (exhibits least balanced)
open BHMain.Physical (actual_hadamard)
open Butson.SheetMeasure.Physical (Balanced balanced_tensor balanced_pair)
open Butson.SheetMeasure.CurveRows (attainable)

/-- A primitive tenth root occurs as a quotient with the marked axes. -/
private theorem primitive : IsPrimitiveRoot (-tone (1 : ZMod 5)) 10 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have five : IsPrimitiveRoot (tone (1 : ZMod 5)) 5 := by
    rw [tone, show (1 : ZMod 5).val = 1 from rfl, pow_one]
    exact BHT10.Fourier.primitive 5
  have two : IsPrimitiveRoot (-1 : ℂ) 2 := IsPrimitiveRoot.neg_one 0 (by decide)
  have cop : Nat.Coprime (orderOf (-1 : ℂ)) (orderOf (tone (1 : ZMod 5))) := by
    rw [← two.eq_orderOf, ← five.eq_orderOf]
    decide
  rw [IsPrimitiveRoot.iff_orderOf, ← neg_one_mul (tone (1 : ZMod 5)),
    (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime cop,
    ← two.eq_orderOf, ← five.eq_orderOf]

private theorem rectangle (hn : BHInversionBorder.normalized 5) :
    exhibits (seed 5) (-tone (1 : ZMod 5)) := by
  obtain ⟨col, row, letter⟩ := hn
  refine ⟨(true, 1), (false, 0), (true, 1), (false, 0), ?_⟩
  rw [(letter 1).2, row, row, col, mul_one, one_mul, one_mul]

private theorem defect : gap (seed 5) = 5 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := BHT10Inversion.comparison 5 (by decide)
  change BHT10Inversion.full Complex.ofRealHom (seed 5) -
    BHT10Inversion.full (Rat.castHom ℂ) (seed 5) = 5
  rw [h.2.2.2.2.1, h.2.2.2.2.2.1]
  decide

private theorem signs (r : ℕ) : Balanced (walsh r) := by
  let B : Matrix Bool Bool ℂ := Matrix.of fun i j => if i && j then -1 else 1
  have h : hadamard B := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      cases i <;> cases j <;> norm_num [B]
    · intro i
      cases i <;> norm_num [B, Fintype.sum_bool, Fintype.card_bool]
    · intro i k ne
      cases i <;> cases k <;> first | exact False.elim (ne rfl) |
        norm_num [B, Fintype.sum_bool]
  exact balanced_tensor (balanced h) r

private theorem product_level (r : ℕ) (pw : ∀ i j, seed 5 i j ^ 10 = 1)
    (box : exhibits (seed 5) (-tone (1 : ZMod 5))) :
    IsLeast (attainable (product (seed 5) (walsh r))) 10 := by
  apply least (by decide) primitive
  · intro i j
    rw [product, Matrix.of_apply, mul_pow, pw, one_mul, walsh, Matrix.of_apply,
      ← Finset.prod_pow]
    apply Finset.prod_eq_one
    intro t _
    split <;> norm_num
  · obtain ⟨a, b, c, d, he⟩ := box
    let z : (Fin r → Bool) := fun _ => false
    have one : walsh r z z = 1 := by simp [walsh, z]
    refine ⟨(a, z), (b, z), (c, z), (d, z), ?_⟩
    simpa only [product, Matrix.of_apply, one, mul_one] using he

theorem answer : claim := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨hh, hn, powers, _⟩ := BHInversionBorder.answer 5 (by decide)
  have box := rectangle hn
  refine ⟨hh, hn, least (by decide) primitive powers box, defect, ?_⟩
  intro r
  have count : Fintype.card (Fin r → Bool) = 2 ^ r := by
    simp [Fintype.card_bool]
  have hw := actual_hadamard (signs r)
  refine ⟨count, hw, ?_, actual_hadamard (balanced_pair (balanced hh) (signs r)),
    product_level r powers box, ?_⟩
  · rw [Fintype.card_prod, count, (BHT10Inversion.comparison 5 (by decide)).1]
  · have lower : 2 ^ r ≤ rational (walsh r) := by
      let z : (Fin r → Bool) := fun _ => false
      rw [rational, BHMain.Exceptional.cut_full _ _ hw z z, count]
      have pos : 0 < (2 : ℕ) ^ r := pow_pos (by decide) r
      omega
    have h := amplification hh hw
    rw [defect] at h
    omega

end BHInversionWalsh
end
