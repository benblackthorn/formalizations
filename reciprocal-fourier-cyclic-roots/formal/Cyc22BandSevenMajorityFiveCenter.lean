module

import Cyc22BandEight64NoHoleUnequalAffine
import Cyc22BandEight64FullSignedScale
public import Cyc22BandSevenMajorityFiveAxes

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open AdjFold.Twelve
open AdjFold.Twelve.DoubleIndex (material slices by_keys fork)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

noncomputable section

open BandEight.NoHole64 (mount mount_card mount_sum evenDict evenDict_covers)
open BandEight.NoHole64.FullSigned (mount_inter)
open BandEight.ConstantRows (oriented_sizes)

private theorem triple_mounted (z s : K) (hs : s ≠ 0) (S : Finset K) (three : S.card = 3) :
    (∑ y ∈ mount z s S,y) = 3*z + s*(∑ y ∈ S,y) := by
  have inj : Function.Injective (fun y : K => z+s*y) :=
    fun _ _ h => mul_left_cancel₀ hs (add_left_cancel h)
  rw [mount,Finset.sum_image inj.injOn,Finset.sum_add_distrib,Finset.sum_const,
    nsmul_eq_mul,three,Nat.cast_ofNat,Finset.mul_sum]

/-- The four-set fixes the center; the triple fixes the scale only
when its centered sum is nonzero. Both layers keep the same scale. -/
theorem column_parameters {V : Shore}
    (hv : V.card = 7) (four : majority V = 4) (cap : doubles V ≤ 1) :
    ∃ β : Fin 2, ∃ c d : K, ∃ i j : Fin 30,
      d ≠ 0 ∧ keys V β = mount c d (evenDict i) ∧
      keys V (opp β) = mount c d (shortDict j) ∧ (evenDict i ∩ shortDict j).card ≤ 1 := by
  obtain ⟨β,p,n⟩ := pick_bit V 4 3 hv four
  let c : K := (∑ y ∈ keys V β,y) / 4
  have hc : 4*c = ∑ y ∈ keys V β,y := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ (by decide : (4 : K) ≠ 0)
  let g := (∑ y ∈ keys V (opp β),y) - 3*c
  let d : K := if g = 0 then 1 else g
  have hd : d ≠ 0 := by
    unfold d
    split
    · exact one_ne_zero
    · assumption
  obtain ⟨P,hp,hP⟩ := normalize_keys (keys V β) c d hd
  obtain ⟨N,hn,hN⟩ := normalize_keys (keys V (opp β)) c d hd
  have cp := hp.trans p
  have cn := hn.trans n
  have sp := mount_sum c d hd P cp
  have sn := triple_mounted c d hd N cn
  rw [← hP] at sp
  rw [← hN] at sn
  have ep : (∑ y ∈ P,y) = 0 := by
    apply mul_left_cancel₀ hd
    linear_combination -sp - hc
  have en : d * (∑ y ∈ N,y) = g := by
    unfold g
    linear_combination -sn
  have nt : (∑ y ∈ N,y) = 0 ∨ (∑ y ∈ N,y) = 1 := by
    by_cases zero : g = 0
    · left
      exact (mul_eq_zero.mp (en.trans zero)).resolve_left hd
    · right
      apply mul_left_cancel₀ hd
      rw [en,mul_one,show d = g by exact ite_eq_right zero]
  obtain ⟨i,hi⟩ := evenDict_covers cp ep
  obtain ⟨j,hj⟩ := triple_cover cn nt
  have inter := (oriented_sizes V β).2.2
  rw [hP,hN,mount_inter _ _ hd,mount_card _ _ hd] at inter
  refine ⟨β,c,d,i,j,hd,?_⟩
  rw [hi,hj]
  exact ⟨hP,hN,inter.le.trans cap⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
