module

public import ConductorDescent.Applications.CensusRotations
import ConductorDescent.Applications.CensusUnits

/-!
# Invariance under the generators

Dilation permutes the unit steps, digit scaling preserves each
triple weight and adjunction interchanges the two outer digits
at the reversed site. The product treats the two rows symmetrically.
-/

public section

namespace ConductorDescent.Census

variable {m : ZMod 24} {k : ZMod 5}

private theorem weighted_dilate (hm : m * m = 1) (w : Word) (s : ZMod 24) :
    weighted (fun x => w (m * x)) s = weighted w (m * s) := by
  rw [weighted, weighted, ← Equiv.sum_comp (timePerm hm)
    (fun x => weight (w (x - m * s)) (w x) (w (x + m * s)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_sub, mul_add]
  rfl

theorem classKey_dilate (P : Words) (hm : m * m = 1) :
    classKey (dilate m P) = classKey P := by
  unfold classKey
  conv => rhs; rw [← Equiv.sum_comp (timePerm hm)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have he : timePerm hm s * timePerm hm s = s * s := by
    change m * s * (m * s) = _
    rw [mul_mul_mul_comm, hm, one_mul]
  simp only [dilate, weighted_dilate hm, he]
  rfl

private theorem weighted_scale (hk : k ≠ 0) (w : Word) (m : ZMod 24) :
    weighted (fun x => k * w x) m = weighted w m := by
  simp only [weighted, weight_scale k hk]

theorem classKey_scale (P : Words) (hk : k ≠ 0) :
    classKey (scale k P) = classKey P := by
  simp only [classKey, scale, weighted_scale hk]

private theorem weighted_adjoint (w : Word) (m : ZMod 24) :
    weighted (adjoint w) m = weighted w m := by
  rw [weighted, weighted, ← Equiv.sum_comp (Equiv.neg _)
    (fun x => weight (w (x - m)) (w x) (w (x + m)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hs (a b c : ZMod 5) : weight (-a) (-b) (-c) = weight a b c := by
    simpa only [neg_one_mul] using weight_scale (-1) (by decide) a b c
  simp only [adjoint, Equiv.neg_apply, hs, neg_add, sub_eq_add_neg, neg_neg]
  exact weight_swap _ _ _

theorem classKey_first_adjoint (P : Words) : classKey (adjoint P.1, P.2) = classKey P := by
  simp only [classKey, weighted_adjoint]

theorem classKey_second_adjoint (P : Words) : classKey (P.1, adjoint P.2) = classKey P := by
  simp only [classKey, weighted_adjoint]

theorem classKey_swap (P : Words) : classKey P.swap = classKey P := by
  simp only [classKey, Prod.fst_swap, Prod.snd_swap, Nat.mul_comm (weighted P.2 _)]

end ConductorDescent.Census
