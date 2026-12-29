module

public import RFT41CyclicKernelExchange
public import Mathlib.Data.Fintype.Powerset

public section

/- Neutral fold. -/
noncomputable section
namespace RF.T41.Fourteen
open RF.T41.Cyclic

/-- Pair of time and frequency masks modulo fourteen. -/
abbrev Masks := (Finset (ZMod 14)) × (Finset (ZMod 14))
/-- Pair of possible mask cardinalities from zero to fourteen. -/
abbrev Widths := Fin 15 × Fin 15

theorem card14 (s : (Finset (ZMod 14))) : s.card ≤ 14 := by
  simpa [ZMod.card] using Finset.card_le_univ s

private theorem cardOther (s : (Finset (ZMod 14))) :
    (sᶜ : (Finset (ZMod 14))).card = 14 - s.card := by
  rw [Finset.card_compl, ZMod.card]

/-- Mask size as an index bounded by fourteen. -/
@[expose] def sizeKey (s : (Finset (ZMod 14))) : Fin 15 := ⟨s.card, Nat.lt_succ_of_le (card14 s)⟩
/-- Cardinalities of the two masks as a pair. -/
@[expose] def widths (p : Masks) : Widths := (sizeKey p.1, sizeKey p.2)

/-- Rank of the selected physical Fourier submatrix. -/
@[expose] def actual (q : ℂ) (p : Masks) : ℕ := (physical q p.1 p.2).rank

/-- Smaller mask cardinality minus the assigned rank. -/
@[expose] def defect (r : Masks → ℕ) (p : Masks) : ℕ :=
  min p.1.card p.2.card - r p

/-- Rank defect signed by the parity of the total mask size. -/
@[expose] def signed (r : Masks → ℕ) (p : Masks) : ℤ :=
  (-1 : ℤ) ^ (p.1.card + p.2.card) * (defect r p : ℤ)

/-- Signed defect sum at a fixed pair of mask sizes. -/
@[expose] def bucket (r : Masks → ℕ) (w : Widths) : ℤ :=
  ∑ p : Masks, if widths p = w then signed r p else 0

/-- Ordered widths with combined size at most fourteen. -/
@[expose] def sectors : Finset Widths :=
  Finset.univ.filter fun w => w.1.val ≤ w.2.val ∧ w.1.val + w.2.val ≤ 14

/-- Multiplicity from exchange of masks and reflection across total width fourteen. -/
@[expose] def multiplicity (w : Widths) : ℤ :=
  (if w.1.val = w.2.val then 1 else 2) *
  (if w.1.val + w.2.val = 14 then 1 else 2)

private def anti : Masks ≃ Masks where
  toFun p := (p.2ᶜ, p.1ᶜ)
  invFun p := (p.2ᶜ, p.1ᶜ)
  left_inv := by rintro ⟨B,U⟩; simp
  right_inv := by rintro ⟨B,U⟩; simp

private def mir (i : Fin 15) : Fin 15 := ⟨14 - i.val, by omega⟩
private theorem mir_mir (i : Fin 15) : mir (mir i) = i := by
  apply Fin.ext
  change 14 - (14 - i.val) = i.val
  omega

private def turn : Widths ≃ Widths where
  toFun w := (mir w.2, mir w.1)
  invFun w := (mir w.2, mir w.1)
  left_inv := by rintro ⟨a,b⟩; simp [mir_mir]
  right_inv := by rintro ⟨a,b⟩; simp [mir_mir]

private theorem signed_swap (q : ℂ) (p : Masks) :
    signed (actual q) p.swap = signed (actual q) p := by
  obtain ⟨B,U⟩ := p
  have h : physical q U B = (physical q B U).transpose := by
    ext i k
    change q ^ (i.val.val * k.val.val) = q ^ (k.val.val * i.val.val)
    rw [Nat.mul_comm]
  simp [signed, defect, actual, h, Matrix.rank_transpose, Nat.add_comm, min_comm]

private theorem sign28 (i j : ℕ) (e : i+j = 28) : (-1 : ℤ)^i = (-1 : ℤ)^j := by
  have a : (-1 : ℤ)^i * (-1)^j = 1 := by rw [← pow_add, e]; norm_num
  have b : (-1 : ℤ)^j * (-1)^j = 1 := by rw [← mul_pow]; norm_num
  exact mul_right_cancel₀ (pow_ne_zero j (by norm_num : (-1 : ℤ) ≠ 0)) (a.trans b.symm)

private theorem signed_anti (q : ℂ) (hq : IsPrimitiveRoot q 14) (p : Masks) :
    signed (actual q) (anti p) = signed (actual q) p := by
  obtain ⟨B,U⟩ := p
  have l : (physical q B U).rank ≤ U.card := by
    simpa using Matrix.rank_le_card_width (physical q B U)
  have r : (physical q Uᶜ Bᶜ).rank ≤ (Bᶜ : (Finset (ZMod 14))).card := by
    simpa only [Fintype.card_coe] using Matrix.rank_le_card_width (physical q Uᶜ Bᶜ)
  have d := kernel_exchange14 hq B U
  have hb := card14 B
  have hu := card14 U
  have d' : defect (actual q) (Uᶜ, Bᶜ) = defect (actual q) (B,U) := by
    change min (Uᶜ : (Finset (ZMod 14))).card (Bᶜ : (Finset (ZMod 14))).card -
      (physical q Uᶜ Bᶜ).rank =
      min B.card U.card - (physical q B U).rank
    rw [cardOther B] at d r
    rw [cardOther U, cardOther B]
    omega
  have h := sign28 ((Uᶜ : (Finset (ZMod 14))).card + (Bᶜ : (Finset (ZMod 14))).card)
    (B.card + U.card)
    (by rw [cardOther U, cardOther B]; omega)
  change signed (actual q) (Uᶜ,Bᶜ) = signed (actual q) (B,U)
  unfold signed
  rw [d']
  exact congrArg (fun z : ℤ => z * (defect (actual q) (B,U) : ℤ)) h

private theorem transport (q : ℂ) (e : Masks ≃ Masks) (f : Widths ≃ Widths)
    (tag : ∀ p, widths (e p) = f (widths p))
    (inv : ∀ p, signed (actual q) (e p) = signed (actual q) p) (w : Widths) :
    bucket (actual q) (f w) = bucket (actual q) w := by
  unfold bucket
  rw [← Equiv.sum_comp e (fun p => if widths p = f w then signed (actual q) p else 0)]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [tag, inv]
  simp

private theorem halve (F m : Widths → ℤ) (e : Widths ≃ Widths)
    (inv : ∀ w, F (e w) = F w) (two : ∀ w, m w + m (e w) = 2) :
    (∑ w, F w) = ∑ w, m w * F w := by
  have h : 2 * (∑ w, F w) =
      (∑ w, m w * F w) + (∑ w, m (e w) * F (e w)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro w _
    rw [inv, ← add_mul, two]
  rw [Equiv.sum_comp e (fun w => m w * F w)] at h
  omega

private def up (w : Widths) : ℤ :=
  if w.1.val ≤ w.2.val then (if w.1.val = w.2.val then 1 else 2) else 0

private def low (w : Widths) : ℤ :=
  if w.1.val + w.2.val ≤ 14 then (if w.1.val + w.2.val = 14 then 1 else 2) else 0

/-- Signed rank defects, before subtraction from the uniform term.
No statement about boundary losses is included here. -/
theorem signed_fold (q : ℂ) (hq : IsPrimitiveRoot q 14) :
    (∑ p : Masks, signed (actual q) p) = ∑ w ∈ sectors, multiplicity w * bucket (actual q) w := by
  have hx := transport q (Equiv.prodComm (Finset (ZMod 14)) (Finset (ZMod 14)))
    (Equiv.prodComm (Fin 15) (Fin 15)) (fun _ => rfl) (signed_swap q)
  have hy := transport q anti turn (by
    intro p
    have hs : ∀ s : (Finset (ZMod 14)), sizeKey sᶜ = mir (sizeKey s) := by
      intro s
      apply Fin.ext
      exact cardOther s
    change (sizeKey p.2ᶜ, sizeKey p.1ᶜ) = (mir (sizeKey p.2), mir (sizeKey p.1))
    rw [hs, hs]) (signed_anti q hq)
  have u2 : ∀ w : Widths, up w + up (Equiv.prodComm _ _ w) = 2 := by
    rintro ⟨a,b⟩
    change up (a,b) + up (b,a) = 2
    dsimp only [up]; split_ifs <;> omega
  have l2 : ∀ w : Widths, low w + low (turn w) = 2 := by
    rintro ⟨a,b⟩
    change low (a,b) + low (mir b,mir a) = 2
    dsimp only [low, mir]; split_ifs <;> omega
  have uy : ∀ w : Widths, up (turn w) = up w := by
    rintro ⟨a,b⟩
    change up (mir b,mir a) = up (a,b)
    dsimp only [up, mir]; split_ifs <;> omega
  calc
    _ = ∑ w, bucket (actual q) w := by
      unfold bucket
      rw [Finset.sum_comm]
      simp
    _ = ∑ w, up w * bucket (actual q) w := halve _ _ _ hx u2
    _ = ∑ w, low w * (up w * bucket (actual q) w) :=
      halve (fun w => up w * bucket (actual q) w) low turn (by
        intro w
        rw [uy, hy]) l2
    _ = _ := by
      unfold sectors
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro w _
      unfold low up multiplicity
      by_cases h : w.1.val ≤ w.2.val <;>
        by_cases k : w.1.val + w.2.val ≤ 14 <;> simp [h,k]
      split_ifs <;> ring

end RF.T41.Fourteen
