module

public import Cyc22ReverseParityOrder
public import Cyc22RestOrder

/-! Reversible affine row and column coordinates on the same root. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open TwoDouble.Seed TwoDouble.Top

attribute [local instance] primeFact

theorem copies (u v a b : F) (S : Keys) :
    copy u v (copy a b S) = copy (u+v*a) (v*b) S := by
  unfold copy
  rw [Finset.image_image]
  apply Finset.image_congr
  intro x _
  simp only [Function.comp_apply]
  ring

theorem undo_copy {b : F} (hb : b ≠ 0) (a : F) (S : Keys) :
    copy (-(b⁻¹*a)) b⁻¹ (copy a b S) = S := by
  rw [copies, neg_add_cancel, inv_mul_cancel₀ hb]
  simp [copy]

theorem pull_copy {b : F} (hb : b ≠ 0) (m n : F) (S : Keys) :
    copy m b⁻¹ (copy 0 (b*n) S) = copy m n S := by
  rw [copies, mul_zero, add_zero, inv_mul_cancel_left₀ hb]

theorem normalize {q : C22ProjectiveRoot} {a b m n : F}
    {M N C D : Keys} (hb : b ≠ 0) :
    FaultAt q (copy a b M) (copy a b N) (copy m n C) (copy m n D) ↔
    FaultAt q M N (copy 0 (b*n) C) (copy 0 (b*n) D) := by
  constructor
  · rw [← pull_copy hb m n C, ← pull_copy hb m n D]
    rintro ⟨A,B,h⟩
    have w := push_channels (c := -(b⁻¹*a)) (inv_ne_zero hb) h
    rw [undo_copy hb, undo_copy hb] at w
    exact ⟨_,_,w⟩
  · have f (S : Keys) : copy (-(b*m)) b (copy m n S) = copy 0 (b*n) S := by
      rw [copies, neg_add_cancel]
    rw [← f C, ← f D]
    rintro ⟨A,B,h⟩
    exact ⟨_,_,push_channels (c := a) hb h⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
