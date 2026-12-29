module

public import Cyc22R2TwoSiteFourierEvaluation
public import Cyc22PrimeElevenInverseChannelSupport
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Card

public section

/-! Literal output partition from a two-site input and the cap of ten. The primitive-root bound
is the injectivity of its eleven powers, not a rank or lattice theorem. The two output supports
are disjoint and their union is precisely the complement of the actual missing key. No
sign-class selection in this leaf. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval supportSites)

local notation "χ" => c22R2PrimeCharacter

theorem c22R2_mem_supportSites {K : Type*} [Field K] (w : ZMod 11 → K) (y : ZMod 11) :
    y ∈ supportSites w ↔ w y ≠ 0 := by
  classical
  simp only [supportSites, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Support of the Fourier transform of the input sum in the two-site case. -/
@[expose] def c22R2PlusSupport {K : Type*} [Field K] (ξ : K) (a b : ZMod 11 → K) :
    Finset (ZMod 11) := supportSites (fourierEval ξ (fun x => a x + b x))

/-- Support of the Fourier transform of the input difference in the two-site case. -/
@[expose] def c22R2MinusSupport {K : Type*} [Field K] (ξ : K) (a b : ZMod 11 → K) :
    Finset (ZMod 11) := supportSites (fourierEval ξ (fun x => a x - b x))

/-- Two distinct sites giving exactly the support of the second input. -/
structure C22R2ActualTwoSites {K : Type*} [Field K] (b : ZMod 11 → K) where
  /-- First of the two nonzero sites of the input signal. -/
  x0 : ZMod 11
  /-- Second of the two nonzero sites of the input signal. -/
  x1 : ZMod 11
  x_ne : x0 ≠ x1
  b0_ne : b x0 ≠ 0
  b1_ne : b x1 ≠ 0
  b_off : ∀ x, x ≠ x0 → x ≠ x1 → b x = 0

theorem c22R2_exists_actualTwoSites_of_support_card_two {K : Type*} [Field K]
    (b : ZMod 11 → K) (hB : (supportSites b).card = 2) :
    Nonempty (C22R2ActualTwoSites b) := by
  classical
  obtain ⟨x0, x1, hNe, hPair⟩ := Finset.card_eq_two.mp hB
  have h0 : x0 ∈ supportSites b := by simp [hPair]
  have h1 : x1 ∈ supportSites b := by simp [hPair]
  refine ⟨⟨x0, x1, hNe, (c22R2_mem_supportSites b x0).1 h0,
    (c22R2_mem_supportSites b x1).1 h1, ?_⟩⟩
  intro x hx0 hx1
  by_contra hn
  have hx := (c22R2_mem_supportSites b x).2 hn
  simp [hPair, hx0, hx1] at hx

private theorem c22R2_twoSite_eval_factored {K : Type*} [Field K] {ξ : K}
    (hξ : IsPrimitiveRoot ξ 11) {b : ZMod 11 → K} (S : C22R2ActualTwoSites b)
    (y : ZMod 11) :
    fourierEval ξ b y =
      χ ξ (S.x0 * y) * (b S.x0 + b S.x1 * χ ξ ((S.x1 - S.x0) * y)) := by
  have hAdd : S.x1 * y = S.x0 * y + (S.x1 - S.x0) * y := by ring
  rw [c22R2TwoSite_fourierEval hξ b S.x0 S.x1 S.x_ne S.b_off, hAdd,
    c22R2PrimeCharacter_add hξ]; ring

theorem c22R2_twoSite_fourier_zero_unique {K : Type*} [Field K] {ξ : K}
    (hξ : IsPrimitiveRoot ξ 11) {b : ZMod 11 → K} (S : C22R2ActualTwoSites b)
    {y z : ZMod 11} (hy : fourierEval ξ b y = 0) (hz : fourierEval ξ b z = 0) :
    y = z := by
  let : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩
  let d := S.x1 - S.x0
  have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm S.x_ne)
  have hRoots (t : ZMod 11) (ht : fourierEval ξ b t = 0) :
      b S.x0 + b S.x1 * χ ξ (d * t) = 0 := by
    rw [c22R2_twoSite_eval_factored hξ S] at ht
    exact (mul_eq_zero.mp ht).resolve_left (c22R2PrimeCharacter_ne_zero hξ _)
  have hScaled : b S.x1 * χ ξ (d * y) = b S.x1 * χ ξ (d * z) :=
    add_left_cancel ((hRoots y hy).trans (hRoots z hz).symm)
  have hChar : χ ξ (d * y) = χ ξ (d * z) := mul_left_cancel₀ S.b1_ne hScaled
  have hKey : d * y = d * z := ZMod.val_injective 11
    (hξ.pow_inj (ZMod.val_lt (d * y)) (ZMod.val_lt (d * z)) hChar)
  exact mul_left_cancel₀ hd hKey

theorem c22R2_fourier_zero_off_output_union {K : Type*} [Field K] [CharZero K]
    {ξ : K} (hξ : IsPrimitiveRoot ξ 11) (a b : ZMod 11 → K) (y : ZMod 11)
    (hOut : y ∉ c22R2PlusSupport ξ a b ∪ c22R2MinusSupport ξ a b) :
    fourierEval ξ a y = 0 ∧ fourierEval ξ b y = 0 := by
  classical
  have hPlus : fourierEval ξ (fun x => a x + b x) y = 0 := by
    by_contra hn
    have hm : y ∈ c22R2PlusSupport ξ a b := (c22R2_mem_supportSites _ y).2 hn
    exact hOut (Finset.mem_union.mpr (Or.inl hm))
  have hMinus : fourierEval ξ (fun x => a x - b x) y = 0 := by
    by_contra hn
    have hm : y ∈ c22R2MinusSupport ξ a b := (c22R2_mem_supportSites _ y).2 hn
    exact hOut (Finset.mem_union.mpr (Or.inr hm))
  have hz := c22PrimeEleven_inverseChannel_sameSite_zero_iff hξ a b y
  exact ⟨hz.1.mp (by rw [hPlus, hMinus, add_zero]),
    hz.2.1.mp (by rw [hPlus, hMinus, sub_self])⟩

/-- Disjoint output supports covering all but the common missing frequency. -/
structure C22R2ActualOutputPartition {K : Type*} [Field K]
    (ξ : K) (a b : ZMod 11 → K) where
  /-- Unique output residue where both transforms vanish. -/
  missing : ZMod 11
  b_fourier_zero : ∀ y, fourierEval ξ b y = 0 ↔ y = missing
  a_fourier_at_missing : fourierEval ξ a missing = 0
  b_support_eq_union :
    supportSites (fourierEval ξ b) = c22R2PlusSupport ξ a b ∪ c22R2MinusSupport ξ a b
  union_eq_erase : c22R2PlusSupport ξ a b ∪ c22R2MinusSupport ξ a b =
    (Finset.univ : Finset (ZMod 11)).erase missing
  disjoint_supports : Disjoint (c22R2PlusSupport ξ a b) (c22R2MinusSupport ξ a b)
  total_card : (c22R2PlusSupport ξ a b).card + (c22R2MinusSupport ξ a b).card = 10

/-- The cap forces a unique omitted original key and exact disjoint cover. -/
theorem c22R2_exists_actualOutputPartition_of_twoSite_cap {K : Type*} [Field K] [CharZero K]
    {ξ : K} (hξ : IsPrimitiveRoot ξ 11) (a : ZMod 11 → K) {b : ZMod 11 → K}
    (S : C22R2ActualTwoSites b)
    (hCap : (c22R2PlusSupport ξ a b).card + (c22R2MinusSupport ξ a b).card ≤ 10) :
    Nonempty (C22R2ActualOutputPartition ξ a b) := by
  classical
  let C := c22R2PlusSupport ξ a b
  let D := c22R2MinusSupport ξ a b
  let H := supportSites (fourierEval ξ b)
  have hCap' : C.card + D.card ≤ 10 := hCap
  have hContained : H ⊆ C ∪ D := by
    intro y hy
    by_contra hNot
    exact ((c22R2_mem_supportSites (fourierEval ξ b) y).1 hy)
      (c22R2_fourier_zero_off_output_union hξ a b y hNot).2
  have hCount := Finset.card_union_add_card_inter C D
  have hProper : (C ∪ D).card < (Finset.univ : Finset (ZMod 11)).card := by
    rw [Finset.card_univ, ZMod.card]
    omega
  obtain ⟨y0, _, hMissing⟩ := Finset.exists_mem_notMem_of_card_lt_card hProper
  obtain ⟨ha0, hb0⟩ := c22R2_fourier_zero_off_output_union hξ a b y0 hMissing
  have hExact (y : ZMod 11) : fourierEval ξ b y = 0 ↔ y = y0 :=
    ⟨fun hy => c22R2_twoSite_fourier_zero_unique hξ S hy hb0, fun hy => hy.symm ▸ hb0⟩
  have hErase : H = (Finset.univ : Finset (ZMod 11)).erase y0 := by
    apply Finset.ext
    intro y
    simpa only [H, c22R2_mem_supportSites, Finset.mem_erase, Finset.mem_univ, and_true] using
      not_congr (hExact y)
  have hTen : H.card = 10 := by
    rw [hErase, Finset.card_erase_of_mem (Finset.mem_univ y0),
      Finset.card_univ, ZMod.card]
  have hLower := Finset.card_le_card hContained
  have hUnion : H = C ∪ D := Finset.eq_of_subset_of_card_le hContained (by omega)
  have hDisj : Disjoint C D := (Finset.card_union_eq_card_add_card).mp (by omega)
  have hTot : C.card + D.card = 10 := by omega
  exact ⟨⟨y0, hExact, ha0, hUnion, hUnion.symm.trans hErase, hDisj, hTot⟩⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
