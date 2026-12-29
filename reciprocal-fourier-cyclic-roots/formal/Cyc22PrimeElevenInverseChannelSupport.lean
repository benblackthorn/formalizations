module

public import Cyc22PrimeElevenFourierInverseComposition

public section

/-! Same-site, live and support transfer for the inverse of the two actual C22 CRT channels. Use
characteristic zero only to discard the nonzero scalars 2 and 22 in the original field, before
any residue operation. Input support stats (s,r) and output stats (t,e) exchange. The last
arithmetic lemma consumes two named rigid bounds; it does not prove either rigid dichotomy or
any cap-ten classification. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval supportSites)

private theorem c22PrimeEleven_inverse_prewords {K : Type*} [Field K]
    (ξ : K) (a b : ZMod 11 → K) :
    let A := fourierEval ξ (fun x => a x+b x)
    let B := fourierEval ξ (fun x => a x-b x)
    (fun y => A y+B y) = (fun y => (2 : K)*fourierEval ξ a y) ∧
      (fun y => A y-B y) = (fun y => (2 : K)*fourierEval ξ b y) := by
  intro A B
  constructor <;> funext y <;>
    simp only [A,B,fourierEval,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib] <;>
    ring

/-- All four readbacks are at exactly the same site in their own
physical parity position. The scalars are removed only in K. -/
theorem c22PrimeEleven_inverseChannel_sameSite_zero_iff
    {K : Type*} [Field K] [CharZero K] {ξ : K}
    (hξ : IsPrimitiveRoot ξ 11) (a b : ZMod 11 → K) :
    let A := fourierEval ξ (fun x => a x+b x)
    let B := fourierEval ξ (fun x => a x-b x)
    ∀ x : ZMod 11,
      (A x+B x = 0 ↔ fourierEval ξ a x = 0) ∧
      (A x-B x = 0 ↔ fourierEval ξ b x = 0) ∧
      (fourierEval (ξ⁻¹) (fun y => A y+B y) x = 0 ↔ a x = 0) ∧
      (fourierEval (ξ⁻¹) (fun y => A y-B y) x = 0 ↔ b x = 0) := by
  intro A B x
  obtain ⟨hPreA,hPreB⟩ := c22PrimeEleven_inverse_prewords ξ a b
  obtain ⟨hBackA,hBackB⟩ := c22PrimeEleven_fourierEval_inverse_channels hξ a b
  have h0 : A x+B x = (2 : K)*fourierEval ξ a x := congrFun hPreA x
  have h1 : A x-B x = (2 : K)*fourierEval ξ b x := congrFun hPreB x
  have h2 : fourierEval (ξ⁻¹) (fun y => A y+B y) x = (22 : K)*a x := congrFun hBackA x
  have h3 : fourierEval (ξ⁻¹) (fun y => A y-B y) x = (22 : K)*b x := congrFun hBackB x
  have hTwo : (2 : K) ≠ 0 := by norm_num
  have hTwentyTwo : (22 : K) ≠ 0 := by norm_num
  simp only [h0,h1,h2,h3,mul_eq_zero,hTwo,hTwentyTwo,false_or,true_and]

private theorem c22PrimeEleven_ne_zero_of_sameSite_zero_iff {K : Type*} [Field K]
    {f g : ZMod 11 → K} (h : ∀ x, f x = 0 ↔ g x = 0) (hg : g ≠ 0) : f ≠ 0 := by
  intro hf
  apply hg
  funext x
  exact (h x).mp (congrFun hf x)

/-- Both reverse inputs, both inverse prewords, and both inverse
outputs are live when the two original inputs and outputs were live. -/
theorem c22PrimeEleven_inverseChannels_live
    {K : Type*} [Field K] [CharZero K] {ξ : K}
    (hξ : IsPrimitiveRoot ξ 11) (a b : ZMod 11 → K)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hA : fourierEval ξ (fun x => a x+b x) ≠ 0)
    (hB : fourierEval ξ (fun x => a x-b x) ≠ 0) :
    let A := fourierEval ξ (fun x => a x+b x)
    let B := fourierEval ξ (fun x => a x-b x)
    A ≠ 0 ∧ B ≠ 0 ∧
      (fun y => A y+B y) ≠ 0 ∧ (fun y => A y-B y) ≠ 0 ∧
      fourierEval (ξ⁻¹) (fun y => A y+B y) ≠ 0 ∧
      fourierEval (ξ⁻¹) (fun y => A y-B y) ≠ 0 := by
  intro A B
  have hBackA : fourierEval (ξ⁻¹) (fun y => A y+B y) ≠ 0 :=
    c22PrimeEleven_ne_zero_of_sameSite_zero_iff
      (fun x => (c22PrimeEleven_inverseChannel_sameSite_zero_iff hξ a b x).2.2.1) ha
  have hBackB : fourierEval (ξ⁻¹) (fun y => A y-B y) ≠ 0 :=
    c22PrimeEleven_ne_zero_of_sameSite_zero_iff
      (fun x => (c22PrimeEleven_inverseChannel_sameSite_zero_iff hξ a b x).2.2.2) hb
  have hPreA : (fun y => A y+B y) ≠ 0 := by
    intro h
    apply hBackA
    rw [h]
    funext x
    simp [fourierEval]
  have hPreB : (fun y => A y-B y) ≠ 0 := by
    intro h
    apply hBackB
    rw [h]
    funext x
    simp [fourierEval]
  exact ⟨hA,hB,hPreA,hPreB,hBackA,hBackB⟩

/-- Total support of the two literal parity words, and the number of
sites in their smaller support. -/
@[expose] def c22PrimeElevenShoreSupportStats {K : Type*} [Field K]
    (a b : ZMod 11 → K) : ℕ × ℕ :=
  ((supportSites a).card + (supportSites b).card,
    min (supportSites a).card (supportSites b).card)

/-- The ordered pair of stats ((s,r),(t,e)). -/
@[expose] def c22PrimeElevenChannelSupportStats {K : Type*} [Field K]
    (ξ : K) (a b : ZMod 11 → K) : (ℕ × ℕ) × (ℕ × ℕ) :=
  (c22PrimeElevenShoreSupportStats a b,
    c22PrimeElevenShoreSupportStats
      (fourierEval ξ (fun x => a x+b x)) (fourierEval ξ (fun x => a x-b x)))

/-- The inverse reads ((t,e),(s,r)) with the same support convention. -/
theorem c22PrimeEleven_inverseChannels_supportStats_swap
    {K : Type*} [Field K] [CharZero K] {ξ : K}
    (hξ : IsPrimitiveRoot ξ 11) (a b : ZMod 11 → K) :
    c22PrimeElevenChannelSupportStats (ξ⁻¹)
      (fourierEval ξ (fun x => a x+b x)) (fourierEval ξ (fun x => a x-b x)) =
      Prod.swap (c22PrimeElevenChannelSupportStats ξ a b) := by
  classical
  let A := fourierEval ξ (fun x => a x+b x)
  let B := fourierEval ξ (fun x => a x-b x)
  have hSetA : supportSites (fourierEval (ξ⁻¹) (fun y => A y+B y)) = supportSites a := by
    ext x
    have h := (c22PrimeEleven_inverseChannel_sameSite_zero_iff hξ a b x).2.2.1
    change (fourierEval (ξ⁻¹) (fun y => A y+B y) x = 0 ↔ a x = 0) at h
    simp only [supportSites,Finset.mem_filter,Finset.mem_univ,true_and]
    exact not_congr h
  have hSetB : supportSites (fourierEval (ξ⁻¹) (fun y => A y-B y)) = supportSites b := by
    ext x
    have h := (c22PrimeEleven_inverseChannel_sameSite_zero_iff hξ a b x).2.2.2
    change (fourierEval (ξ⁻¹) (fun y => A y-B y) x = 0 ↔ b x = 0) at h
    simp only [supportSites,Finset.mem_filter,Finset.mem_univ,true_and]
    exact not_congr h
  change (c22PrimeElevenShoreSupportStats A B,
    c22PrimeElevenShoreSupportStats (fourierEval (ξ⁻¹) (fun y => A y+B y))
      (fourierEval (ξ⁻¹) (fun y => A y-B y))) =
    (c22PrimeElevenShoreSupportStats A B,c22PrimeElevenShoreSupportStats a b)
  refine Prod.ext rfl ?_
  simp only [c22PrimeElevenShoreSupportStats,hSetA,hSetB]

/-- Arithmetic only: the forward and reverse rigid bounds cannot
both hold at cap ten. No dichotomy premise is proved here. -/
theorem c22PrimeEleven_both_rigid_bounds_false (s r t e : ℕ)
    (hTimeCap : s ≤ 10) (hFrequencyCap : t ≤ 10)
    (hForwardRigidBound : r+12 ≤ s+e) (hReverseRigidBound : e+12 ≤ t+r) : False := by
  omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
