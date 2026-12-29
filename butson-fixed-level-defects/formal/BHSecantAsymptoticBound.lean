module

public import BHSecantAsymptoticStatement

import BHSecantCounts

/-! A return permutation has at most p cycles. Each slope group has positive
index. Summing gives a uniform upper bound on every gap at that prime. -/

public section

namespace Butson.Secant

open Equiv Finset

private theorem gap_le {p : ℕ} [Fact p.Prime] (π : Perm (ZMod p)) :
    gap π ≤ p * (p - 1) * (p - 2) := by
  have hb : (∑ x, b π x) ≤ p * p := by
    have h := sum_le_sum (s := univ) (fun x _ => cycles_le π x)
    rwa [sum_const, card_univ, ZMod.card, smul_eq_mul] at h
  have hm : p ≤ ∑ x, m π x := by
    have h := sum_le_sum (s := univ) (fun x _ => show 1 ≤ m π x from Subgroup.index_pos)
    rwa [sum_const, card_univ, ZMod.card, smul_eq_mul, mul_one] at h
  rw [gap, realCount, rationalCount, Nat.sub_le_iff_le_add]
  refine (Nat.add_le_add_left (Nat.mul_le_mul_left (p - 1) hb) _).trans ?_
  refine le_trans ?_ (Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.mul_le_mul_left (p - 1) hm) _) _)
  have hp := (Fact.out : p.Prime).two_le
  have hs : 2 * p ≤ p ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right p hp
  have he : 2 * p ^ 2 + (p - 1) * (p * p) + 2 * p =
      p * (p - 1) * (p - 2) + (3 * p ^ 2 + (p - 1) * p) + p := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hp
    rw [hk, show 2 + k - 1 = k + 1 by omega, show 2 + k - 2 = k by omega]
    ring
  omega

/-- The finite maximum is over all single exceptional permutations. -/
theorem gap_bound : GapBound := by
  intro p _ _
  refine ⟨fun π => ⟨fun c => ⟨cycles_le π c, Subgroup.index_pos⟩, ?_⟩, ?_⟩
  · exact Finset.le_sup (f := gap) (Finset.mem_univ π)
  · exact Finset.sup_le fun π _ => gap_le π

end Butson.Secant
