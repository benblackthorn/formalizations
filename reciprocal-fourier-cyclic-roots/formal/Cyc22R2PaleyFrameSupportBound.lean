module

public import Cyc22R2SignedSumPullback
public import Cyc22FourSignClassScalarInvariance
public import Mathlib.Data.Finset.Card

public section

/-! With the literal two-site sign frame supplied, a four-site sign class forces every original
zero of a to be the same midpoint. The actual support has at least ten sites. Not supplied here:
construct the frame, with class card four and zero excluded, from two b sites and the two actual
output support caps. That requires the exact missing key, disjoint output supports, and their
pointwise signed readback. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (supportSites)

/-- Midpoint of the two original time sites modulo eleven. -/
def C22R2PaleyFrame.originalMidpoint {K : Type*} [Field K] {ξ : K}
    {a b : ZMod 11 → K} (P : C22R2PaleyFrame ξ a b) : ZMod 11 :=
  (2 : ZMod 11)⁻¹ * (P.x0 + P.x1)

theorem c22R2_actual_zero_eq_originalMidpoint {K : Type*} [Field K] [CharZero K]
    {ξ : K} (hξ : IsPrimitiveRoot ξ 11) {a b : ZMod 11 → K} (P : C22R2PaleyFrame ξ a b)
    (hCard : P.signClass.card = 4) (hT0 : (0 : ZMod 11) ∉ P.signClass)
    (x : ZMod 11) (hZero : a x = 0) : x = P.originalMidpoint := by
  let : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩
  let v := P.timeKey x
  have hSum := c22R2_signedSum_eq_of_actual_zero hξ P x hZero
  obtain ⟨hv0, hv1, hImages⟩ :=
    c22R2SignedSum_eq_gives_literal_images hξ P.signClass hCard hT0 v hSum
  have hV := c22_fourSignClass_two_mul_eq_one_of_signed_images_eq
    P.signClass hCard hT0 v hv0 hv1 hImages
  let d := P.x1 - P.x0
  have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm P.x_ne)
  have hRead : d * v = x - P.x0 := mul_inv_cancel_left₀ hd (x - P.x0)
  have hDiff : (2 : ZMod 11) * (x - P.x0) = d := by
    calc
      _ = d * (2 * v) := by rw [← hRead]; ring
      _ = d := by rw [hV, mul_one]
  have hX : (2 : ZMod 11) * x = P.x0 + P.x1 := by
    calc
      _ = (2 : ZMod 11) * (x - P.x0) + 2 * P.x0 := by ring
      _ = _ := by rw [hDiff]; dsimp only [d]; ring
  have hTwo : (2 : ZMod 11) ≠ 0 := by decide
  apply mul_left_cancel₀ hTwo
  exact hX.trans (mul_inv_cancel_left₀ hTwo (P.x0 + P.x1)).symm

/-- All ten original sites other than the midpoint belong to the support. -/
theorem c22R2_left_support_card_ge_ten_of_paleyFrame {K : Type*} [Field K] [CharZero K]
    {ξ : K} (hξ : IsPrimitiveRoot ξ 11) {a b : ZMod 11 → K} (P : C22R2PaleyFrame ξ a b)
    (hCard : P.signClass.card = 4) (hT0 : (0 : ZMod 11) ∉ P.signClass) :
    10 ≤ (supportSites a).card := by
  classical
  have hSub : (Finset.univ : Finset (ZMod 11)).erase P.originalMidpoint ⊆ supportSites a := by
    intro x hx
    have hxNe := (Finset.mem_erase.mp hx).1
    simp only [supportSites, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun hz => hxNe (c22R2_actual_zero_eq_originalMidpoint hξ P hCard hT0 x hz)
  calc
    10 = ((Finset.univ : Finset (ZMod 11)).erase P.originalMidpoint).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ P.originalMidpoint),
        Finset.card_univ, ZMod.card]
    _ ≤ _ := Finset.card_le_card hSub

theorem c22R2_inputCap_false_of_four_sign_paleyFrame {K : Type*} [Field K] [CharZero K]
    {ξ : K} (hξ : IsPrimitiveRoot ξ 11) {a b : ZMod 11 → K} (P : C22R2PaleyFrame ξ a b)
    (hCard : P.signClass.card = 4) (hT0 : (0 : ZMod 11) ∉ P.signClass)
    (hCap : (supportSites a).card + (supportSites b).card ≤ 10) : False := by
  classical
  have hA := c22R2_left_support_card_ge_ten_of_paleyFrame hξ P hCard hT0
  have hx : P.x0 ∈ supportSites b := by
    simpa only [supportSites, Finset.mem_filter, Finset.mem_univ, true_and] using P.b0_ne
  have hB : 0 < (supportSites b).card := Finset.card_pos.mpr ⟨P.x0, hx⟩
  omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
