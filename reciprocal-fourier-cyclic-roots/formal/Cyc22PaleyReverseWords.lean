module

public import Cyc22PaleyReverseRaw
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}

theorem reverse_out (ha : Within X A) {i : F} (hi : i ∉ X) : A i = 0 := by
  by_contra hn
  exact hi (ha i hn)

theorem reverse_positive (ha : Disjoint X Y) (v : ChannelsAt q X Y C D A B) :
    A+B ≠ 0 := by
  intro he
  apply v.nontrivial
  have hh (i : F) : A i + B i = 0 := congrFun he i
  have hz : A = 0 := by
    funext i
    change A i = 0
    by_contra hn
    have hb := reverse_out v.right (Finset.disjoint_left.mp ha (v.left i hn))
    exact hn (by simpa only [hb,add_zero] using hh i)
  exact ⟨hz,by simpa only [hz,zero_add] using he⟩

theorem reverse_hole (v : ChannelsAt q X Y C D A B) (t : F) {i : F} (hi : i ∉ X ∪ Y) :
    reverseRaw q (A+B) t i = 0 := by
  have hx : i ∉ X := fun h => hi (Finset.mem_union.mpr (.inl h))
  have hy : i ∉ Y := fun h => hi (Finset.mem_union.mpr (.inr h))
  rw [reverseRaw,Pi.add_apply,reverse_out v.left hx,reverse_out v.right hy,
    zero_add,zero_mul,zero_mul]

theorem reverse_slice (q : C22ProjectiveRoot) (ha : Disjoint X Y)
    (hx : Within X A) (hy : Within Y B) (d : F) :
    (∑ i ∈ X, (A+B) i * capWave q (d*i)) = ft q A d := by
  rw [ft_wave]
  calc
    _ = ∑ i ∈ X, A i * capWave q (d*i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Pi.add_apply,reverse_out hy (Finset.disjoint_left.mp ha hi),add_zero]
    _ = _ := by
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
      rw [reverse_out hx hi,zero_mul]

theorem reverse_negative (ha : Disjoint X Y) (v : ChannelsAt q X Y C D A B) (t : F)
    {d : F} (hd : d ∈ D) :
    signSum X Y (fun i => reverseRaw q (A+B) t i * capWave q ((d-t)*i)) = 0 := by
  have he (i : F) : reverseRaw q (A+B) t i * capWave q ((d-t)*i) =
      (A+B) i * capWave q (d*i) * 11 := by
    rw [reverseRaw,mul_right_comm _ (11 : ℂ),mul_assoc _ (capWave q (t*i)),
      ← capWave_add,show t*i+(d-t)*i = d*i by ring]
  have hm := v.minus d hd
  rw [ft_sub,Pi.sub_apply] at hm
  simp only [signSum,he,← Finset.sum_mul]
  rw [reverse_slice q ha v.left v.right,add_comm A B,reverse_slice q ha.symm v.right v.left,
    ← sub_mul,hm,zero_mul]

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
