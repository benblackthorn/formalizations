module

public import PSFlatData
import Mathlib.Data.Nat.Choose.Bounds

/-! Lower bounds for the probability of a monochromatic sumset of prescribed dimension. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

private theorem sum_choose_le {k : ℕ} (hk : 1 ≤ k) (D : ℕ) :
    (∑ i ∈ Finset.Icc 0 D, k.choose i) ≤ (D + 1) * k ^ D := by
  have hbound : ∀ i ∈ Finset.Icc 0 D, k.choose i ≤ k ^ D := fun i hi =>
    (Nat.choose_le_pow k i).trans (Nat.pow_le_pow_right hk (Finset.mem_Icc.mp hi).2)
  simpa only [Nat.card_Icc, Nat.sub_zero, smul_eq_mul] using
    Finset.sum_le_card_nsmul _ _ _ hbound

private theorem flat_cost {k r : ℕ} (d : ℕ) (hk : 1 ≤ k) (hkr : k ≤ r) :
    (∑ i ∈ Finset.Icc 0 (d + 1), k.choose i) +
      (r - k) * ∑ i ∈ Finset.Icc 0 d, k.choose i ≤ (d + 2) * r * k ^ d := by
  calc
    _ ≤ (d + 2) * k ^ (d + 1) + (r - k) * ((d + 2) * k ^ d) := by
      refine Nat.add_le_add (sum_choose_le hk (d + 1)) (Nat.mul_le_mul_left _ ?_)
      exact (sum_choose_le hk d).trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    _ = (d + 2) * r * k ^ d := by
      rw [pow_succ', mul_left_comm (r - k), ← mul_add, ← add_mul, Nat.add_sub_of_le hkr,
        mul_assoc]

private theorem zero_on_flat_count {n D k r : ℕ} (T : Finset (Term n D))
    (hzero : ∀ f : Coeff n D, (∀ s ∈ T, f s = 0) → ZeroOnFlat k r f) :
    Fintype.card (Coeff n D) ≤ Nat.card {f : Coeff n D // ZeroOnFlat k r f} * 2 ^ T.card := by
  let clear : Coeff n D → Coeff n D := fun f s => if s ∈ T then 0 else f s
  let save : Coeff n D → {f : Coeff n D // ZeroOnFlat k r f} × (↥T → F) := fun f =>
    (⟨clear f, hzero _ (fun s hs => by simp [clear, hs])⟩, fun s => f s.val)
  have hinj : Function.Injective save := by
    intro f g heq
    obtain ⟨hflat, hcoeff⟩ := Prod.mk.inj heq
    have hclear : clear f = clear g := congrArg Subtype.val hflat
    funext s
    by_cases hs : s ∈ T
    · exact congrFun hcoeff ⟨s, hs⟩
    · simpa [clear, hs] using congrFun hclear s
  have hcard := Fintype.card_le_of_injective save hinj
  rw [Fintype.card_prod, Fintype.card_fun (α := ↥T), Fintype.card_coe, ZMod.card] at hcard
  rwa [Nat.card_eq_fintype_card]

/-- Setting all active coefficients to zero costs at most (d + 2) r k^d bits. -/
theorem zero_on_flat_bound (ha : ActiveSupport) : ZeroOnFlatBound := by
  intro d _
  refine ⟨d + 2, Nat.succ_pos _, ?_⟩
  intro n k r hk hkr hrn
  obtain ⟨hcard, hinactive⟩ := ha n d k r 0 hkr hrn
  have hcost := hcard.trans (flat_cost d hk hkr)
  refine le_trans (zero_on_flat_count (activeTerms n (d + 1) k r 0) ?_)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hcost))
  intro f hf x hx y hy
  apply Finset.sum_eq_zero
  intro s _
  by_cases hs : s ∈ activeTerms n (d + 1) k r 0
  · rw [hf s hs, zero_mul]
  · rw [hinactive s (Nat.zero_le _) hs x hx y hy, mul_zero]

/-- The coordinate flat and its extension witness a monochromatic sumset
of affine dimension at least r whenever the polynomial vanishes on their sum. -/
theorem span_lower_of_flat (hg : FlatGeometry) (hz : ZeroOnFlatBound) : SpanLower := by
  intro d hd
  obtain ⟨C, hC, hbound⟩ := hz d hd
  refine ⟨C, hC, ?_⟩
  intro n k r hk hkr hrn
  refine (hbound n k r hk hkr hrn).trans (Nat.mul_le_mul_right _ ?_)
  refine Nat.card_le_card_of_injective _ (Subtype.impEmbedding _ _ ?_).injective
  intro f hf
  obtain ⟨hA, hB, hspan⟩ := hg n k r hkr hrn
  exact ⟨initialFlat n k, extendedFlat n k r, 0, hA.ge, hB, hspan, hf⟩

/-- Taking r = k gives the monochromatic lower bound with exponent C k^(d + 1). -/
theorem flat_witness_of_span (hs : SpanLower) (d : ℕ) (hd : 2 ≤ d) : FlatWitness d := by
  obtain ⟨C, hC, hbound⟩ := hs d hd
  refine ⟨C, hC, ?_⟩
  intro n k hk hkn
  rw [pow_succ', ← mul_assoc]
  refine (hbound n k k hk le_rfl hkn).trans (Nat.mul_le_mul_right _ ?_)
  refine Nat.card_le_card_of_injective _ (Subtype.impEmbedding _ _ ?_).injective
  rintro f ⟨A, B, c, hA, hB, _, hmono⟩
  exact ⟨A, B, c, hA, hB, hmono⟩

end PolynomialSums
