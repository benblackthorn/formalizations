module

public import Cyc22RankTwentyW1RectangleAffineTransport
public import Cyc22RankTwentyW1TwoRowSignedCountMoments
public import Mathlib.Data.Fintype.EquivFin

public section

/-! The only pending input in this file is the characteristic-zero row equality to integral
count equality. No source of the original rectangle, overlap-one rank conclusion, labelled-mask
enumeration, or build. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Equality of exponent counts required by matching canonical two-row differences. -/
@[expose] def C22RankTwentyW1CanonicalKernelCountInput : Prop :=
  ∀ (ζ : ℂ), IsPrimitiveRoot ζ 11 → ∀ j k : ZMod 11,
    c22RankTwentyW1RectangleKernel ζ c22RankTwentyW1CanonicalMinority 0 j -
      c22RankTwentyW1RectangleKernel ζ c22RankTwentyW1CanonicalMinority 1 j =
    c22RankTwentyW1RectangleKernel ζ c22RankTwentyW1CanonicalMinority 0 k -
      c22RankTwentyW1RectangleKernel ζ c22RankTwentyW1CanonicalMinority 1 k →
    ∀ r : ZMod 11,
      c22RankTwentyW1TwoRowExponentCount c22RankTwentyW1CanonicalMinority j r =
        c22RankTwentyW1TwoRowExponentCount c22RankTwentyW1CanonicalMinority k r

/-- Three candidate column keys two, six and ten. -/
abbrev c22RankTwentyW1ForcedColumnKeys : Finset (ZMod 11) := {2,6,10}

/-- Any literal pair of distinct rows in the rectangle forces the same
three-key column mask after that pair is normalized to (0,1). -/
theorem c22RankTwentyW1_normalized_columns_eq_of_two_rows
    (hCounts : C22RankTwentyW1CanonicalKernelCountInput)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 11) (C B : Finset (ZMod 11))
    (hB : B.card = 3) (hDis : Disjoint C B)
    (hRec : C22RankTwentyW1AdditiveRectangle ζ c22RankTwentyW1CanonicalMinority C B)
    (a b : ZMod 11) (ha : a ∈ C) (hb : b ∈ C) (hba : b ≠ a) :
    B.image (c22RankTwentyW1TimeAffineEquiv a (b-a) (sub_ne_zero.mpr hba)).symm =
      c22RankTwentyW1ForcedColumnKeys := by
  let d := b-a
  have hd : d ≠ 0 := sub_ne_zero.mpr hba
  let e := c22RankTwentyW1TimeAffineEquiv a d hd
  have ha0 : e.symm a = 0 := by
    change (a-a)/d = 0
    simp
  have hb1 : e.symm b = 1 := by
    change d/d = 1
    exact div_self hd
  have h0 : (0 : ZMod 11) ∈ C.image e.symm := Finset.mem_image.mpr ⟨a,ha,ha0⟩
  have h1 : (1 : ZMod 11) ∈ C.image e.symm := Finset.mem_image.mpr ⟨b,hb,hb1⟩
  have hB0 : (0 : ZMod 11) ∉ B.image e.symm := by
    intro hj
    obtain ⟨j,hj,hj0⟩ := Finset.mem_image.mp hj
    have hja : j = a := e.symm.injective (hj0.trans ha0.symm)
    exact (Finset.disjoint_left.mp hDis ha) (hja ▸ hj)
  have hB1 : (1 : ZMod 11) ∉ B.image e.symm := by
    intro hj
    obtain ⟨j,hj,hj1⟩ := Finset.mem_image.mp hj
    have hjb : j = b := e.symm.injective (hj1.trans hb1.symm)
    exact (Finset.disjoint_left.mp hDis hb) (hjb ▸ hj)
  have hCard : (B.image e.symm).card = 3 :=
    (Finset.card_image_of_injective B e.symm.injective).trans hB
  have hR : C22RankTwentyW1AdditiveRectangle (ζ ^ d.val) c22RankTwentyW1CanonicalMinority
      (C.image e.symm) (B.image e.symm) :=
    c22RankTwentyW1_additiveRectangle_normalize ζ hζ
        c22RankTwentyW1CanonicalMinority C B a d hd hRec
  change B.image e.symm = c22RankTwentyW1ForcedColumnKeys
  apply c22RankTwentyW1_minority_eq_of_two_row_canonical_counts (B.image e.symm) hCard hB0 hB1
  intro j hj k hk
  exact hCounts _ (c22RankTwentyW1_primitive_affine_root ζ hζ d hd)
    j k (hR 0 h0 1 h1 j hj k hk)

/-- The two specified preimages already rule out all nonidentity
multipliers. Checking 2 first leaves only 1,4,9; checking 6 rules
out 4 and 9. No subset enumeration is used. -/
theorem c22RankTwentyW1_multiplier_eq_one_of_two_preimages (e : ZMod 11)
    (he : e ≠ 0) (hTwo : (2 : ZMod 11)/e ∈ c22RankTwentyW1ForcedColumnKeys)
    (hSix : (6 : ZMod 11)/e ∈ c22RankTwentyW1ForcedColumnKeys) : e = 1 := by
  have hMul {r : ZMod 11} (h : (2 : ZMod 11)/e = r) : r*e = 2 :=
    (congrArg (fun z : ZMod 11 => z*e) h.symm).trans (div_mul_cancel₀ _ he)
  change (2 : ZMod 11)/e ∈ ({2,6,10} : Finset (ZMod 11)) at hTwo
  rcases Finset.mem_insert.mp hTwo with h2 | hrest
  · exact mul_left_cancel₀ (by decide : (2 : ZMod 11) ≠ 0)
      ((hMul h2).trans (mul_one _).symm)
  · rcases Finset.mem_insert.mp hrest with h6 | hlast
    · have he4 : e = 4 := mul_left_cancel₀ (by decide : (6 : ZMod 11) ≠ 0)
        ((hMul h6).trans (by decide : (2 : ZMod 11) = 6*4))
      rw [he4] at hSix
      exact ((by decide +kernel : (6 : ZMod 11)/4 ∉ c22RankTwentyW1ForcedColumnKeys) hSix).elim
    · have h10 : (2 : ZMod 11)/e = 10 := Finset.mem_singleton.mp hlast
      have he9 : e = 9 := mul_left_cancel₀ (by decide : (10 : ZMod 11) ≠ 0)
        ((hMul h10).trans (by decide : (2 : ZMod 11) = 10*9))
      rw [he9] at hSix
      exact ((by decide +kernel : (6 : ZMod 11)/9 ∉ c22RankTwentyW1ForcedColumnKeys) hSix).elim

theorem c22RankTwentyW1_no_canonical_three_by_three_rectangle
    (hCounts : C22RankTwentyW1CanonicalKernelCountInput)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 11) (C B : Finset (ZMod 11))
    (hC : C.card = 3) (hB : B.card = 3) (hDis : Disjoint C B)
    (hRec : C22RankTwentyW1AdditiveRectangle ζ c22RankTwentyW1CanonicalMinority C B) :
    False := by
  let rows : Fin 3 ≃ ↥C := (Finset.equivFinOfCardEq hC).symm
  let a := (rows 0).val
  let b := (rows 1).val
  let c := (rows 2).val
  have hba : b ≠ a := fun h => (by decide : (1 : Fin 3) ≠ 0) (rows.injective (Subtype.ext h))
  have hca : c ≠ a := fun h => (by decide : (2 : Fin 3) ≠ 0) (rows.injective (Subtype.ext h))
  have hcb : c ≠ b := fun h => (by decide : (2 : Fin 3) ≠ 1) (rows.injective (Subtype.ext h))
  let d := b-a
  let d' := c-a
  have hd : d ≠ 0 := sub_ne_zero.mpr hba
  have hd' : d' ≠ 0 := sub_ne_zero.mpr hca
  let g := c22RankTwentyW1TimeAffineEquiv a d hd
  let g' := c22RankTwentyW1TimeAffineEquiv a d' hd'
  have hFirst : B.image g.symm = c22RankTwentyW1ForcedColumnKeys :=
    c22RankTwentyW1_normalized_columns_eq_of_two_rows hCounts ζ hζ C B hB hDis hRec
      a b (rows 0).property (rows 1).property hba
  have hSecond : B.image g'.symm = c22RankTwentyW1ForcedColumnKeys :=
    c22RankTwentyW1_normalized_columns_eq_of_two_rows hCounts ζ hζ C B hB hDis hRec
      a c (rows 0).property (rows 2).property hca
  let e := d'/d
  have he : e ≠ 0 := div_ne_zero hd' hd
  have he1 : e ≠ 1 := by
    intro hh
    have hGap : d' = d := (div_eq_one_iff_eq hd).mp hh
    apply hcb
    calc
      c = d' + a := by dsimp only [d']; ring
      _ = d + a := congrArg (fun z : ZMod 11 => z+a) hGap
      _ = b := by dsimp only [d]; ring
  have hPreimage (t : ZMod 11) (ht : t ∈ c22RankTwentyW1ForcedColumnKeys) :
      t/e ∈ c22RankTwentyW1ForcedColumnKeys := by
    have ht' : t ∈ B.image g.symm := by rw [hFirst]; exact ht
    obtain ⟨j,hj,hjt⟩ := Finset.mem_image.mp ht'
    have hj' : g'.symm j ∈ B.image g'.symm := Finset.mem_image.mpr ⟨j,hj,rfl⟩
    rw [hSecond] at hj'
    have hRead : t/e = g'.symm j := by
      rw [← hjt]
      change ((j-a)/d)/(d'/d) = (j-a)/d'
      exact div_div_div_cancel_right₀ hd _ _
    rw [hRead]
    exact hj'
  exact he1 (c22RankTwentyW1_multiplier_eq_one_of_two_preimages e he
    (hPreimage 2 (by decide)) (hPreimage 6 (by decide)))

theorem c22RankTwentyW1_no_three_by_three_rectangle_of_two_masks
    (hCounts : C22RankTwentyW1CanonicalKernelCountInput)
    (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 11) (T C B : Finset (ZMod 11))
    (hT : T = c22RankTwentyW1CanonicalMinority ∨ T = {3,7,8,9})
    (hC : C.card = 3) (hB : B.card = 3) (hDis : Disjoint C B)
    (hRec : C22RankTwentyW1AdditiveRectangle ζ T C B) : False := by
  rcases hT with rfl | rfl
  · exact c22RankTwentyW1_no_canonical_three_by_three_rectangle hCounts ζ hζ C B hC hB hDis hRec
  · have hSwap := c22RankTwentyW1_additiveRectangle_reflected_transpose ζ {3,7,8,9} C B hRec
    have hReflect : c22RankTwentyW1ReflectedMinority {3,7,8,9} =
        c22RankTwentyW1CanonicalMinority := by decide
    rw [hReflect] at hSwap
    exact c22RankTwentyW1_no_canonical_three_by_three_rectangle hCounts ζ hζ B C hB hC
      hDis.symm hSwap

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
