module

public import Cyc22R2ActualOutputPartition
public import Mathlib.Data.Finset.Lattice.Lemmas

public section

/-! On the plus support the transforms agree; on the minus support they are opposite. Both
alternatives refer to the same original Fourier key. No normalized four-sign class or global
sign has been chosen here. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval)

private theorem c22R2_not_in_both_outputs {K : Type*} [Field K] {ξ : K}
    {a b : ZMod 11 → K} (P : C22R2ActualOutputPartition ξ a b) (y : ZMod 11)
    (hPlus : y ∈ c22R2PlusSupport ξ a b) (hMinus : y ∈ c22R2MinusSupport ξ a b) :
    False := by
  have hEmpty := Finset.disjoint_iff_inter_eq_empty.mp P.disjoint_supports
  have h : y ∈ c22R2PlusSupport ξ a b ∩ c22R2MinusSupport ξ a b :=
    Finset.mem_inter.mpr ⟨hPlus, hMinus⟩
  simp [hEmpty] at h

theorem c22R2_fourier_eq_on_actual_plus_support {K : Type*} [Field K] {ξ : K}
    {a b : ZMod 11 → K} (P : C22R2ActualOutputPartition ξ a b) (y : ZMod 11)
    (hPlus : y ∈ c22R2PlusSupport ξ a b) :
    fourierEval ξ a y = fourierEval ξ b y := by
  classical
  have hMinus : fourierEval ξ (fun x => a x - b x) y = 0 := by
    by_contra hn
    exact c22R2_not_in_both_outputs P y hPlus ((c22R2_mem_supportSites _ y).2 hn)
  apply sub_eq_zero.mp
  simpa only [fourierEval, sub_mul, Finset.sum_sub_distrib] using hMinus

theorem c22R2_fourier_eq_neg_on_actual_minus_support {K : Type*} [Field K] {ξ : K}
    {a b : ZMod 11 → K} (P : C22R2ActualOutputPartition ξ a b) (y : ZMod 11)
    (hMinus : y ∈ c22R2MinusSupport ξ a b) :
    fourierEval ξ a y = -fourierEval ξ b y := by
  classical
  have hPlus : fourierEval ξ (fun x => a x + b x) y = 0 := by
    by_contra hn
    exact c22R2_not_in_both_outputs P y ((c22R2_mem_supportSites _ y).2 hn) hMinus
  apply eq_neg_of_add_eq_zero_left
  simpa only [fourierEval, add_mul, Finset.sum_add_distrib] using hPlus

/-- Exactly one literal output is occupied at a live b-transform key. -/
theorem c22R2_actual_fourier_sign_cases {K : Type*} [Field K] {ξ : K}
    {a b : ZMod 11 → K} (P : C22R2ActualOutputPartition ξ a b) (y : ZMod 11)
    (hLive : fourierEval ξ b y ≠ 0) :
    (y ∈ c22R2PlusSupport ξ a b ∧ y ∉ c22R2MinusSupport ξ a b ∧
      fourierEval ξ a y = fourierEval ξ b y) ∨
    (y ∈ c22R2MinusSupport ξ a b ∧ y ∉ c22R2PlusSupport ξ a b ∧
      fourierEval ξ a y = -fourierEval ξ b y) := by
  have h : y ∈ c22R2PlusSupport ξ a b ∪ c22R2MinusSupport ξ a b := by
    rw [← P.b_support_eq_union]
    exact (c22R2_mem_supportSites _ y).2 hLive
  rcases Finset.mem_union.mp h with hPlus | hMinus
  · exact Or.inl ⟨hPlus, fun hm => c22R2_not_in_both_outputs P y hPlus hm,
      c22R2_fourier_eq_on_actual_plus_support P y hPlus⟩
  · exact Or.inr ⟨hMinus, fun hp => c22R2_not_in_both_outputs P y hp hMinus,
      c22R2_fourier_eq_neg_on_actual_minus_support P y hMinus⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
