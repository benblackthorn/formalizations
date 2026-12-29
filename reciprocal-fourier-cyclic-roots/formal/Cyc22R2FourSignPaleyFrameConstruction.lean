module

public import Cyc22R2ActualOutputSignRatio
public import Cyc22R2SignedSumPullback
public import Mathlib.Data.Finset.Card

public section

/-! Literal selection of the smaller sign class for the C22 two-site case. The output chart is y
↦ (x1−x0)(y−y0) on the original partition; zero corresponds to the actual omitted key. Taking
plus requires global -1, taking minus requires global +1. No equality of ranks or lattice
premise. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval)

/-- Output support selected by the sum-channel flag. -/
@[expose] def c22R2ChosenOutput {K : Type*} [Field K] (ξ : K) (a b : ZMod 11 → K)
    (takePlus : Bool) : Finset (ZMod 11) :=
  match takePlus with
  | true => c22R2PlusSupport ξ a b
  | false => c22R2MinusSupport ξ a b

/-- Negative sign for the sum channel and positive sign for the difference. -/
@[expose] def c22R2ChosenSignScale (K : Type*) [Field K] (takePlus : Bool) : K :=
  match takePlus with
  | true => -1
  | false => 1

/-- Normalized frequency displacement using the gap of the two input sites. -/
@[expose] def c22R2PartitionChart {K : Type*} [Field K] {ξ : K} {a b : ZMod 11 → K}
    (S : C22R2ActualTwoSites b) (W : C22R2ActualOutputPartition ξ a b) (y : ZMod 11) :
    ZMod 11 := (S.x1 - S.x0) * (y - W.missing)

theorem c22R2PartitionChart_injective {K : Type*} [Field K] {ξ : K} {a b : ZMod 11 → K}
    (S : C22R2ActualTwoSites b) (W : C22R2ActualOutputPartition ξ a b) :
    Function.Injective (c22R2PartitionChart S W) := by
  let : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩
  intro y z h
  have hd : S.x1 - S.x0 ≠ 0 := sub_ne_zero.mpr (Ne.symm S.x_ne)
  have hSub : y - W.missing = z - W.missing := mul_left_cancel₀ hd h
  calc
    y = y - W.missing + W.missing := (sub_add_cancel _ _).symm
    _ = z - W.missing + W.missing := congrArg (fun t : ZMod 11 => t + W.missing) hSub
    _ = z := sub_add_cancel _ _

private theorem c22R2_mem_chart_image_iff {K : Type*} [Field K] {ξ : K}
    {a b : ZMod 11 → K} (S : C22R2ActualTwoSites b) (W : C22R2ActualOutputPartition ξ a b)
    (T : Finset (ZMod 11)) (y : ZMod 11) :
    c22R2PartitionChart S W y ∈ T.image (c22R2PartitionChart S W) ↔ y ∈ T := by
  constructor
  · intro h
    obtain ⟨z, hz, he⟩ := Finset.mem_image.mp h
    exact (c22R2PartitionChart_injective S W he) ▸ hz
  · intro h
    exact Finset.mem_image.mpr ⟨y, h, rfl⟩

theorem c22R2_chosen_class_signed_readback {K : Type*} [Field K] {ξ : K}
    {a b : ZMod 11 → K} (S : C22R2ActualTwoSites b) (W : C22R2ActualOutputPartition ξ a b)
    (takePlus : Bool) (y : ZMod 11) (hy : fourierEval ξ b y ≠ 0) :
    fourierEval ξ a y = c22R2ChosenSignScale K takePlus *
      algebraMap ℤ K (c22R2IntegerSign
        ((c22R2ChosenOutput ξ a b takePlus).image (c22R2PartitionChart S W))
        (c22R2PartitionChart S W y)) * fourierEval ξ b y := by
  cases takePlus with
  | false =>
    have hMem := c22R2_mem_chart_image_iff S W (c22R2MinusSupport ξ a b) y
    rcases c22R2_actual_fourier_sign_cases W y hy with ⟨_, hNot, hEq⟩ | ⟨hIn, _, hEq⟩
    · simpa only [c22R2ChosenOutput, c22R2ChosenSignScale, c22R2IntegerSign,
        hMem, hNot, ite_false, map_one, one_mul] using hEq
    · have hIn' := hMem.2 hIn
      simpa only [c22R2ChosenOutput, c22R2ChosenSignScale, c22R2IntegerSign,
        hIn', ite_true, map_neg, map_one, one_mul, neg_one_mul] using hEq
  | true =>
    have hMem := c22R2_mem_chart_image_iff S W (c22R2PlusSupport ξ a b) y
    rcases c22R2_actual_fourier_sign_cases W y hy with ⟨hIn, _, hEq⟩ | ⟨_, hNot, hEq⟩
    · have hIn' := hMem.2 hIn
      simpa only [c22R2ChosenOutput, c22R2ChosenSignScale, c22R2IntegerSign,
        hIn', ite_true, map_neg, map_one, neg_mul_neg, one_mul] using hEq
    · simpa only [c22R2ChosenOutput, c22R2ChosenSignScale, c22R2IntegerSign,
        hMem, hNot, ite_false, map_one, mul_one, neg_one_mul] using hEq

/-- Paley frame assembled from the original two sites and the output partition. -/
@[expose] def c22R2PaleyFrameFromPartition {K : Type*} [Field K] {ξ : K} {a b : ZMod 11 → K}
    (S : C22R2ActualTwoSites b) (W : C22R2ActualOutputPartition ξ a b)
    (takePlus : Bool) : C22R2PaleyFrame ξ a b where
  x0 := S.x0
  x1 := S.x1
  missing := W.missing
  x_ne := S.x_ne
  b0_ne := S.b0_ne
  b1_ne := S.b1_ne
  b_off := S.b_off
  b_fourier_zero := W.b_fourier_zero
  a_fourier_at_missing := W.a_fourier_at_missing
  signClass := (c22R2ChosenOutput ξ a b takePlus).image (c22R2PartitionChart S W)
  signScale := c22R2ChosenSignScale K takePlus
  signScale_ne := by cases takePlus <;> simp [c22R2ChosenSignScale]
  signed := c22R2_chosen_class_signed_readback S W takePlus

theorem c22R2_paleyFrame_signClass_true
    {K : Type*} [Field K] {ξ : K} {a b : ZMod 11 → K}
    (S : C22R2ActualTwoSites b) (W : C22R2ActualOutputPartition ξ a b) :
    (c22R2PaleyFrameFromPartition S W true).signClass =
      (c22R2PlusSupport ξ a b).image (c22R2PartitionChart S W) := rfl

private theorem c22R2_paleyFrameFromPartition_zero_not_mem {K : Type*} [Field K]
    {ξ : K} {a b : ZMod 11 → K} (S : C22R2ActualTwoSites b)
    (W : C22R2ActualOutputPartition ξ a b) (takePlus : Bool) :
    (0 : ZMod 11) ∉ (c22R2PaleyFrameFromPartition S W takePlus).signClass := by
  intro hz
  change (0 : ZMod 11) ∈
    (c22R2ChosenOutput ξ a b takePlus).image (c22R2PartitionChart S W) at hz
  obtain ⟨y, hy, hZero⟩ := Finset.mem_image.mp hz
  have hAtMissing : c22R2PartitionChart S W W.missing = 0 := by
    simp only [c22R2PartitionChart, sub_self, mul_zero]
  have hY : y = W.missing := c22R2PartitionChart_injective S W (hZero.trans hAtMissing.symm)
  have hUnion : y ∈ c22R2PlusSupport ξ a b ∪ c22R2MinusSupport ξ a b := by
    cases takePlus with
    | false => exact Finset.mem_union.mpr (Or.inr hy)
    | true => exact Finset.mem_union.mpr (Or.inl hy)
  rw [W.union_eq_erase] at hUnion
  exact (Finset.mem_erase.mp hUnion).1 hY

private theorem c22R2_paleyFrameFromPartition_card {K : Type*} [Field K]
    {ξ : K} {a b : ZMod 11 → K} (S : C22R2ActualTwoSites b)
    (W : C22R2ActualOutputPartition ξ a b) (takePlus : Bool) :
    (c22R2PaleyFrameFromPartition S W takePlus).signClass.card =
      (c22R2ChosenOutput ξ a b takePlus).card :=
  Finset.card_image_of_injective _ (c22R2PartitionChart_injective S W)

theorem c22R2_exists_fourSign_paleyFrame_of_output_partition {K : Type*} [Field K]
    {ξ : K} {a b : ZMod 11 → K} (S : C22R2ActualTwoSites b)
    (W : C22R2ActualOutputPartition ξ a b)
    (hMin : min (c22R2PlusSupport ξ a b).card (c22R2MinusSupport ξ a b).card = 4) :
    ∃ P : C22R2PaleyFrame ξ a b,
      P.missing = W.missing ∧ P.signClass.card = 4 ∧ (0 : ZMod 11) ∉ P.signClass := by
  have hMake (takePlus : Bool) (hFour : (c22R2ChosenOutput ξ a b takePlus).card = 4) :
      ∃ P : C22R2PaleyFrame ξ a b,
        P.missing = W.missing ∧ P.signClass.card = 4 ∧ (0 : ZMod 11) ∉ P.signClass :=
    ⟨c22R2PaleyFrameFromPartition S W takePlus, rfl,
      (c22R2_paleyFrameFromPartition_card S W takePlus).trans hFour,
      c22R2_paleyFrameFromPartition_zero_not_mem S W takePlus⟩
  rcases le_total (c22R2PlusSupport ξ a b).card (c22R2MinusSupport ξ a b).card with h | h
  · exact hMake true ((min_eq_left h).symm.trans hMin)
  · exact hMake false ((min_eq_right h).symm.trans hMin)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
