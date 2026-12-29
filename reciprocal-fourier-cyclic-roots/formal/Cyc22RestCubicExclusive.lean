module

public import Cyc22RestCubicLevel

/-! The physical ordered signs pin both exclusive triples. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming reverse_three → three_points

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed

attribute [local instance] primeFact

theorem depress {k u v w : F} (hk : u+v+w = 3*k) (x : F) :
    (x-k)^3 + ((u-k)*(v-k)+(u-k)*(w-k)+(v-k)*(w-k))*(x-k) =
      (u-k)*(v-k)*(w-k) + (tri u v w).eval x := by
  rw [tri_at]
  calc
    _ = (u-k)*(v-k)*(w-k) + (x-u)*(x-v)*(x-w) + (u+v+w-3*k)*(x-k)^2 := by ring
    _ = _ := by rw [hk, sub_self, zero_mul, add_zero]

theorem fault_pair {A B : Keys} (ha : A.card = 5) (hb : B.card = 5)
    (hc : (A ∩ B).card = 2) (hf : SixField.Fault 6 3 A B) :
    ∃ k l : F, l ≠ 0 ∧ A \ B = copy k l pole ∧ B \ A = copy k (-l) pole := by
  obtain ⟨L, M, hl, hm, hne, hp, hg⟩ := hf
  have hs := triple_size ha hc
  have ht := triple_size hb (by rw [Finset.inter_comm]; exact hc : (B ∩ A).card = 2)
  obtain ⟨u, v, w, _, _, _, he⟩ := three_points hs
  obtain ⟨n, n₂, n₃, _, _, _, hn⟩ := three_points ht
  have hn' : n ∈ B \ A := by rw [hn]; simp
  have hm' := triple_level ha hc he hn' hl hm hne hp hg
  have hv : (tri u v w).eval n ≠ 0 := by
    intro hh
    have h : n ∈ A \ B := by rw [he]; exact tri_zero.mp hh
    exact (Finset.mem_sdiff.mp hn').2 (Finset.mem_sdiff.mp h).1
  let k := (u+v+w)/3
  have hk : u+v+w = 3*k := by
    rw [mul_comm]
    exact (div_mul_cancel₀ _ (by decide : (3:F) ≠ 0)).symm
  let c := (u-k)*(v-k)*(w-k)
  let b := (u-k)*(v-k)+(u-k)*(w-k)+(v-k)*(w-k)
  have hd : c ≠ c + (tri u v w).eval n := by
    intro e
    exact hv (add_left_cancel (show c+(tri u v w).eval n = c+0 by rw [add_zero, ← e]))
  refine ⟨k, two_fibres (k := k) (B := b) hs ht hd ?_ ?_⟩
  · intro x hx
    rw [he] at hx
    exact (depress hk x).trans (by rw [tri_zero.mpr hx, add_zero])
  · intro x hx
    exact (depress hk x).trans (by rw [hm' x hx])

theorem actual_pair {q : C22ProjectiveRoot} {p : Masks} (h : Actual q p) (b : Balanced p) :
    ∃ k l : F, l ≠ 0 ∧ keys p.2 0 \ keys p.2 1 = copy k l pole ∧
      keys p.2 1 \ keys p.2 0 = copy k (-l) pole :=
  fault_pair b.1 b.2 h.common h.fault

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
