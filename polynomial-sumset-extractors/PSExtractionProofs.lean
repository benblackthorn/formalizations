module

public import PolynomialSums

/-! Simultaneous extraction from a random tuple of cubics. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

private theorem scaled_bound {d A C k l q r : ℕ} (hq : 0 < q) (hk : k ≤ q * l)
    (hC : q ^ d * A ≤ C) (h : C * r ≤ k ^ d) : A * r ≤ l ^ d := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hq (n := d))
  calc
    q ^ d * (A * r) = q ^ d * A * r := (Nat.mul_assoc ..).symm
    _ ≤ C * r := Nat.mul_le_mul_right _ hC
    _ ≤ k ^ d := h
    _ ≤ (q * l) ^ d := Nat.pow_le_pow_left hk d
    _ = q ^ d * l ^ d := mul_pow ..

/-- If no nonzero parity splits at half the remaining entropy `k - h`, all
weighted bias bounds and both joint error bounds hold simultaneously. -/
theorem extraction_of_cubic (ht : ParityTail 2) (hb : CubicBias)
    (ho : StrongCubicOutput) : CubicExtraction := by
  obtain ⟨Ct, hCt, tail⟩ := ht
  obtain ⟨Cb, _, bias⟩ := hb
  obtain ⟨Co, _, output⟩ := ho
  let C := 27 * (Ct + 4 * (Cb + Co))
  refine ⟨C, by omega, ?_⟩
  intro n k b h m t hk hkn hbpos hsq hcube
  let K := k - h
  have hn : 1 ≤ n := by omega
  have hsize : C * n ≤ K ^ 2 := (Nat.le_mul_of_pos_right _ hbpos).trans hsq
  have hK2 : 2 ≤ K := by
    have hCk : C ≤ K ^ 2 := (Nat.le_mul_of_pos_right _ hn).trans hsize
    by_contra hsmall
    have : K = 1 := by omega
    rw [this, one_pow] at hCk
    omega
  let l := K / 2
  have hl : 1 ≤ l := by omega
  have hlk : l + h ≤ k := by omega
  have hhalf : K ≤ 3 * l := by omega
  have hgap : K ≤ 2 * (K - l) := by omega
  have hsmall : Ct * n ≤ l ^ 2 :=
    scaled_bound (by decide) hhalf (by change 9 * Ct ≤ C; omega) hsize
  have hlarge : Ct * (m + t) ≤ l ^ 3 :=
    scaled_bound (by decide) hhalf (by change 27 * Ct ≤ C; omega) hcube
  have hrare := tail n l m t hl (by omega) hsmall hlarge 0
  have range (D : ℕ) (hD : 4 * D ≤ C) : D * n * b ≤ (K - l) ^ 2 := by
    rw [Nat.mul_assoc] at hsq ⊢
    exact scaled_bound (by decide) hgap hD hsq
  unfold Rare at hrare ⊢
  refine (Nat.mul_le_mul_right _ ?_).trans hrare
  refine Nat.card_le_card_of_injective _ (Subtype.impEmbedding _ _ ?_).injective
  intro f hfail
  by_contra hgood
  apply hfail
  have nonsplit (a : V m) (ha : a ≠ 0) :
      ¬ Splits l (fun x y => eval (∑ i, a i • f i) (x + y)) := by
    intro hs
    apply hgood
    exact ⟨a, ha, by simpa using hs⟩
  intro p q hp hq
  constructor
  · intro a ha u v hu hv H hH L
    exact bias n k l b h hn hl hlk hkn hbpos (range Cb (by omega))
      _ (nonsplit a ha) p q hp hq u v hu hv H hH L
  · intro H hH L r s
    exact output n k l b h m hn hl hlk hkn hbpos (range Co (by omega))
      f nonsplit p q hp hq H hH L r s

end PolynomialSums
