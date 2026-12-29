module

public import Order25PrintedWeightedOperatorStatement
public import Order25GapPairFourier
import Order25GapPairWeightedClock

/-! Evaluate the two coordinate equivalences used to transport the weighted action. -/

public section
noncomputable section

namespace LegendrePairs.Order25.FifthCensus.GapData
open GapPair.WeightedClock renaming val_mul_inv → printedValMulInv
open GapPair.WeightedClock renaming val_inv_mul → printedValInvMul

open GapPair (V Modes pack unpack pack_unpack unpack_pack)

/-- The four Fourier coordinates (s,d,k,x) in the order used for the transport formula. -/
abbrev WeightedPaperSlot := F × F × F × F

/-- The forward move at label w advances the fibre by wx and preserves x. -/
@[expose] def printedWeightedNext (w : Fˣ) (P : F → Equiv.Perm F) :
    WeightedPaperSlot → WeightedPaperSlot
  | (s,d,k,x) =>
    let j := k + (w : F)*x
    let r := (P k).symm (P k s - (w : F)*d)
    (r, ((w⁻¹ : Fˣ) : F)*(P j s - P j r), j, x)

/-- Undo the row and Fourier index updates and move the fibre back by wx. -/
@[expose] def printedWeightedPrev (w : Fˣ) (P : F → Equiv.Perm F) :
    WeightedPaperSlot → WeightedPaperSlot
  | (r,e,j,x) =>
    let k := j - (w : F)*x
    let s := (P j).symm (P j r + (w : F)*e)
    (s, ((w⁻¹ : Fˣ) : F)*(P k s - P k r), k, x)

/-- The permutation of Fourier coordinates given by the forward move and its inverse. -/
def printedWeightedSlotEquiv (w : Fˣ) (P : F → Equiv.Perm F) :
    Equiv.Perm WeightedPaperSlot where
  toFun := printedWeightedNext w P
  invFun := printedWeightedPrev w P
  left_inv := by
    rintro ⟨s,d,k,x⟩
    let j := k + (w : F)*x
    let r := (P k).symm (P k s - (w : F)*d)
    let e := ((w⁻¹ : Fˣ) : F)*(P j s - P j r)
    change printedWeightedPrev w P (r,e,j,x) = (s,d,k,x)
    have hk : j - (w : F)*x = k := by dsimp [j]; ring
    have hs : (P j).symm (P j r + (w : F)*e) = s := by
      dsimp [e]
      rw [← mul_assoc, printedValMulInv, one_mul,
        show P j r + (P j s - P j r) = P j s by ring, Equiv.symm_apply_apply]
    have hd : ((w⁻¹ : Fˣ) : F)*(P k s - P k r) = d := by
      have hr : P k r = P k s - (w : F)*d := Equiv.apply_symm_apply (P k) _
      rw [hr, show P k s - (P k s - (w : F)*d) = (w : F)*d by ring,
        ← mul_assoc, printedValInvMul, one_mul]
    change ((P j).symm (P j r + (w : F)*e),
      ((w⁻¹ : Fˣ) : F)*(P (j - (w : F)*x) ((P j).symm (P j r + (w : F)*e)) -
        P (j - (w : F)*x) r), j - (w : F)*x, x) = (s,d,k,x)
    rw [hk, hs, hd]
  right_inv := by
    rintro ⟨r,e,j,x⟩
    let k := j - (w : F)*x
    let s := (P j).symm (P j r + (w : F)*e)
    let d := ((w⁻¹ : Fˣ) : F)*(P k s - P k r)
    change printedWeightedNext w P (s,d,k,x) = (r,e,j,x)
    have hj : k + (w : F)*x = j := by dsimp [k]; ring
    have hr : (P k).symm (P k s - (w : F)*d) = r := by
      dsimp [d]
      rw [← mul_assoc, printedValMulInv, one_mul,
        show P k s - (P k s - P k r) = P k r by ring, Equiv.symm_apply_apply]
    have he : ((w⁻¹ : Fˣ) : F)*(P j s - P j r) = e := by
      have hs : P j s = P j r + (w : F)*e := Equiv.apply_symm_apply (P j) _
      rw [hs, show P j r + (w : F)*e - P j r = (w : F)*e by ring,
        ← mul_assoc, printedValInvMul, one_mul]
    change ((P k).symm (P k s - (w : F)*d),
      ((w⁻¹ : Fˣ) : F)*(P (k + (w : F)*x) s -
        P (k + (w : F)*x) ((P k).symm (P k s - (w : F)*d))),
      k + (w : F)*x, x) = (r,e,j,x)
    rw [hj, hr, he]

private def orderedWeightedPacket (Y : WeightedPaperSlot → ℂ) : Modes :=
  fun a p => (25 : ℂ)⁻¹ * Y (a.1,-p.2,a.2,p.1)

theorem printedWeightedFourier_pack_read (M : V) (s d k x : F) :
    weightedVelocityFourier M s d k x = (25 : ℂ) * pack M (s,k) (x,-d) := by
  simpa only [weightedVelocityFourier, GapPair.WeightedClock.printedFourier] using
    (GapPair.WeightedClock.printed_fourier_read M s d k x).symm

/-- The invertible Fourier change on velocities with indices ordered as (s,d,k,x). -/
def printedOrderedFourierEquiv : V ≃ (WeightedPaperSlot → ℂ) where
  toFun M z := weightedVelocityFourier M z.1 z.2.1 z.2.2.1 z.2.2.2
  invFun Y := unpack (orderedWeightedPacket Y)
  left_inv M := by
    have h : orderedWeightedPacket
        (fun z => weightedVelocityFourier M z.1 z.2.1 z.2.2.1 z.2.2.2) = pack M := by
      funext a p
      rcases a with ⟨s,k⟩
      rcases p with ⟨x,e⟩
      change (25 : ℂ)⁻¹ * weightedVelocityFourier M s (-e) k x = pack M (s,k) (x,e)
      rw [printedWeightedFourier_pack_read, neg_neg, ← mul_assoc]
      norm_num
    change unpack (orderedWeightedPacket
      (fun z => weightedVelocityFourier M z.1 z.2.1 z.2.2.1 z.2.2.2)) = M
    rw [h, unpack_pack]
  right_inv Y := by
    funext z
    rcases z with ⟨s,d,k,x⟩
    change weightedVelocityFourier (unpack (orderedWeightedPacket Y)) s d k x = Y (s,d,k,x)
    rw [printedWeightedFourier_pack_read, pack_unpack]
    change (25 : ℂ) * ((25 : ℂ)⁻¹ * Y (s,-(-d),k,x)) = Y (s,d,k,x)
    rw [neg_neg, ← mul_assoc]
    norm_num

theorem printedWeightedSlotEquiv_read (w : Fˣ) (P : F → Equiv.Perm F)
    (z : WeightedPaperSlot) :
    printedWeightedSlotEquiv w P z = printedWeightedNext w P z := by rfl

theorem printedOrderedFourierEquiv_read (M : V) (s d k x : F) :
    printedOrderedFourierEquiv M (s,d,k,x) = weightedVelocityFourier M s d k x := by rfl

end LegendrePairs.Order25.FifthCensus.GapData
end
