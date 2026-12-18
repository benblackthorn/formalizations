module

public import ConductorDescent.Applications.CensusMoves
public import ConductorDescent.Applications.CensusFingerprints

/-!
# Independent translations

The two statistics only use relative positions. The five occurrences
of digit one in each balanced word rule out any nontrivial period by
summing their positions modulo twenty-four.
-/

public section

namespace ConductorDescent.Census

theorem tripleSum_shift (w : Word) (u : ZMod 24) :
    tripleSum (shift u w) = tripleSum w := by
  rw [tripleSum, tripleSum, ← Equiv.sum_comp (Equiv.addRight u)
    (fun x => 2 ^ ((w x).val + 5 * (w (x + 1)).val + 25 * (w (x + 2)).val))]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [shift, Equiv.coe_addRight, add_right_comm x u]

theorem pairKey_translate (P : Words) (u v : ZMod 24) :
    pairKey (translate u v P) = pairKey P := by
  simp only [pairKey, translate, tripleSum_shift]

theorem weighted_shift (w : Word) (u m : ZMod 24) :
    weighted (shift u w) m = weighted w m := by
  rw [weighted, weighted, ← Equiv.sum_comp (Equiv.addRight u)
    (fun x => weight (w (x - m)) (w x) (w (x + m)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [shift, Equiv.coe_addRight, sub_eq_add_neg, add_right_comm x u]

theorem classKey_translate (P : Words) (u v : ZMod 24) :
    classKey (translate u v P) = classKey P := by
  simp only [classKey, translate, weighted_shift]

private theorem one_positions {w : Word} (hb : Balanced w) (u : ZMod 24) :
    (∑ x, if shift u w x = 1 then x else 0) + 5 * u =
      ∑ x, if w x = 1 then x else 0 := by
  let S := Finset.univ.filter fun x => shift u w x = 1
  have hc : S.card = 5 := by
    have he := hb 1
    rw [ite_eq_right (by decide : (1 : ZMod 5) ≠ 0), add_zero] at he
    exact (count_pre w 1 (Equiv.addRight u)).trans he
  have ht : (∑ x ∈ S, (x + u)) = ∑ x, if w x = 1 then x else 0 := by
    rw [← Equiv.sum_comp (Equiv.addRight u) (fun x => if w x = 1 then x else 0)]
    exact Finset.sum_filter _ _
  rw [Finset.sum_add_distrib, Finset.sum_const, hc, nsmul_eq_mul, Nat.cast_ofNat] at ht
  rw [← ht, show (∑ x ∈ S, x) = ∑ x, if shift u w x = 1 then x else 0 from
    Finset.sum_filter _ _]

theorem shift_free {w : Word} (hb : Balanced w) {u v : ZMod 24}
    (he : shift u w = shift v w) : u = v := by
  have hh := (one_positions hb u).trans (one_positions hb v).symm
  rw [he] at hh
  exact (by decide : ∀ x y : ZMod 24, 5 * x = 5 * y → x = y) u v (add_left_cancel hh)

end ConductorDescent.Census
