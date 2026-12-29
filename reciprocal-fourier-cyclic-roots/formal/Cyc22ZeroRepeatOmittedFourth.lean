module

public import Cyc22ZeroRepeatOmittedMoments
public import Cyc22BandEightConstantActualQuintic

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows

open scoped BigOperators Classical
open Legendre.Kary.Signed.C22PrimeNewton (primeFact)
attribute [local instance] primeFact

private theorem fourth_dilation (S : Finset K) (o : K)
    (closed : ∀ x ∈ S, o+3*(x-o) ∈ S) :
    (∑ x ∈ S, (x-o)^4) = 0 := by
  let f : K → K := fun x => o+3*(x-o)
  have read (x : K) : f x-o = 3*(x-o) := by dsimp [f]; ring
  have inj : Function.Injective f := by
    intro x y h
    have e : (3 : K)*(x-o) = 3*(y-o) := by rw [← read,← read,h]
    have c := mul_left_cancel₀ (by decide : (3 : K) ≠ 0) e
    exact (sub_add_cancel x o).symm.trans
      ((congrArg (fun t : K => t+o) c).trans (sub_add_cancel y o))
  have image : S.image f = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      exact closed u hu
    · rw [Finset.card_image_of_injective _ inj]
  let A := ∑ x ∈ S, (x-o)^4
  have e : A = (3 : K)^4*A := by
    calc
      A = ∑ x ∈ S.image f, (x-o)^4 := by rw [image]
      _ = ∑ x ∈ S, (f x-o)^4 := by rw [Finset.sum_image inj.injOn]
      _ = _ := by
        rw [show A = ∑ x ∈ S, (x-o)^4 from rfl,Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [read,mul_pow]
  have van : ((3 : K)^4-1)*A = 0 := by rw [sub_mul,one_mul,← e,sub_self]
  exact (mul_eq_zero.mp van).resolve_left (by decide)

theorem omitted_raw_fourth (o eps l : K) (hl : l ∉ level o eps) :
    (∑ x ∈ (level o eps)ᶜ.erase l, (x-o)^4) = -(l-o)^4 := by
  have all := fourth_dilation Finset.univ o (fun _ _ => Finset.mem_univ _)
  have Czero : (∑ x ∈ level o eps, (x-o)^4) = 0 := by
    apply fourth_dilation
    intro x hx
    rw [level_iff,show o+3*(x-o)-o = 3*(x-o) by ring,mul_pow,
      show (3 : K)^5 = 1 by decide,one_mul,level_iff.mp hx]
  have both : (∑ x ∈ level o eps, (x-o)^4) + ∑ x ∈ (level o eps)ᶜ, (x-o)^4 =
      ∑ x : K, (x-o)^4 := by
    rw [← Finset.sum_union disjoint_compl_right,Finset.union_compl]
  rw [Czero,zero_add,all] at both
  have e : (l-o)^4 + ∑ x ∈ (level o eps)ᶜ.erase l, (x-o)^4 = 0 := by
    exact (Finset.add_sum_erase _ (fun x => (x-o)^4) (Finset.mem_compl.mpr hl)).trans both
  linear_combination e

/-- Fourth power sum at the mean of the same five original omitted-column
keys, with the signed original displacement l-o. -/
theorem omitted_centered_fourth (o eps l : K)
    (hs : eps = 1 ∨ eps = -1) (hl : l ∉ level o eps) :
    let L := (level o eps)ᶜ.erase l
    (∑ x ∈ L, ((x-o)+(l-o)/5)^4) = 7*(l-o)^4 := by
  let L := (level o eps)ᶜ.erase l
  let b := l-o
  let d := b/5
  have sz : L.card = 5 := by
    unfold L
    rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr hl),Finset.card_compl,
      level_size o hs,ZMod.card]
  have r1 : (∑ x ∈ L, (x-o)) = -b := by
    simpa only [pow_one] using omitted_raw_power o eps l hl 1 (Or.inl rfl)
  have r2 : (∑ x ∈ L, (x-o)^2) = -b^2 :=
    omitted_raw_power o eps l hl 2 (Or.inr (Or.inl rfl))
  have r3 : (∑ x ∈ L, (x-o)^3) = -b^3 :=
    omitted_raw_power o eps l hl 3 (Or.inr (Or.inr rfl))
  have r4 : (∑ x ∈ L, (x-o)^4) = -b^4 := omitted_raw_fourth o eps l hl
  change (∑ x ∈ L, ((x-o)+d)^4) = 7*b^4
  calc
    _ = (∑ x ∈ L, (x-o)^4) + (4*d)*(∑ x ∈ L, (x-o)^3) +
        (6*d^2)*(∑ x ∈ L, (x-o)^2) + (4*d^3)*(∑ x ∈ L, (x-o)) + 5*d^4 := by
      rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      rw [show 5*d^4 = ∑ _ ∈ L, d^4 by rw [Finset.sum_const,sz,nsmul_eq_mul,Nat.cast_ofNat],
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
      unfold d
      rw [r1,r2,r3,r4,div_eq_mul_inv,show (5 : K)⁻¹ = 9 from
        inv_eq_of_mul_eq_one_right (by decide)]
      have h : (5 : K)*9^4-4*9^3-6*9^2-4*9-1 = 7 := by decide
      linear_combination b^4*h

/-- The elementary coefficient at degree one of the actual centered
five-key alternant is 8(l-o)^4, for every original listing of that set. -/
theorem omitted_centered_e4 (o eps l : K) (hs : eps = 1 ∨ eps = -1)
    (hl : l ∉ level o eps) (w : OmittedFive ((level o eps)ᶜ.erase l)) :
    w.e4 = 8*(l-o)^4 := by
  let L := (level o eps)ᶜ.erase l
  let b := l-o
  have sz : L.card = 5 := by
    unfold L
    rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr hl),Finset.card_compl,
      level_size o hs,ZMod.card]
  have raw : (∑ x ∈ L, (x-o)) = -b := by
    simpa only [pow_one] using omitted_raw_power o eps l hl 1 (Or.inl rfl)
  have cen : omittedCenter L = o-b/5 := by
    rw [Finset.sum_sub_distrib,Finset.sum_const,sz,nsmul_eq_mul,Nat.cast_ofNat] at raw
    unfold omittedCenter
    have sum : (∑ x ∈ L, x) = 5*o-b := by linear_combination raw
    rw [sum,div_eq_mul_inv,div_eq_mul_inv,show (5 : K)⁻¹ = 9 from
        inv_eq_of_mul_eq_one_right (by decide)]
    have h : (5 : K)*9-1=0 := by decide
    linear_combination o*h
  have repro (k : ℕ) :
      (∑ i, (w.t i)^k) = ∑ x ∈ L, ((x-o)+b/5)^k := by
    calc
      _ = ∑ x : ↥L, (x.val - omittedCenter L)^k := w.listing.sum_comp _
      _ = ∑ x ∈ L, (x-omittedCenter L)^k := Finset.sum_coe_sort L (fun x => (x-omittedCenter L)^k)
      _ = _ := by rw [cen]; exact Finset.sum_congr rfl fun _ _ => by ring
  have p2 : w.p2 = b^2 := (repro 2).trans (omitted_centered_powers o eps l hs hl).1
  have p4 : (∑ i, (w.t i)^4) = 7*b^4 := (repro 4).trans (omitted_centered_fourth o eps l hs hl)
  have zero := w.sum_zero sz
  have q2 : w.p2+2*w.e2 = 0 := by
    calc
      _ = (∑ i, w.t i)^2 := by
        simp only [OmittedFive.p2,OmittedFive.e2,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,
          show (0 : Fin 4).succ = 1 by rfl, show (0 : Fin 3).succ.succ = 2 by rfl,
          show (0 : Fin 2).succ.succ.succ = 3 by rfl,
          show (0 : Fin 1).succ.succ.succ.succ = 4 by rfl]
        ring
      _ = 0 := by rw [zero]; simp
  have q4 : (∑ i, (w.t i)^4)+w.e2*w.p2+4*w.e4 = 0 := by
    calc
      _ = (∑ i, w.t i)*(w.p3+w.e3) := by
        simp only [OmittedFive.p2,OmittedFive.p3,OmittedFive.e2,OmittedFive.e3,
          OmittedFive.e4,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,
          show (0 : Fin 4).succ = 1 by rfl, show (0 : Fin 3).succ.succ = 2 by rfl,
          show (0 : Fin 2).succ.succ.succ = 3 by rfl,
          show (0 : Fin 1).succ.succ.succ.succ = 4 by rfl]
        ring
      _ = 0 := by rw [zero,zero_mul]
  rw [p2] at q2
  rw [p2,p4] at q4
  have four : (4 : K)*(w.e4-8*b^4)=0 := by
    have s : (1 : K)-14-8*8 = 0 := by decide
    have h : (8 : K)*(w.e4-8*b^4) = 0 := by
      linear_combination 2*q4-b^2*q2 + b^4*s
    have t : (4 : K)-6*8=0 := by decide
    linear_combination (6 : K)*h + (w.e4-8*b^4)*t
  exact sub_eq_zero.mp ((mul_eq_zero.mp four).resolve_left (by decide))

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.ConstantRows
