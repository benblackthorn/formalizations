module

public import Cyc22DigitsLabelCentralCoefficients

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits.Center

open C22Incidence
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal} {a h r : F}

/-- Difference of the Fourier readings after weighting by quadratic signs. -/
@[expose] def gap (q : C22ProjectiveRoot) (a h : F) (A B : Signal) (r : F) :=
  ft q A r - sign a * sign (r-h) * ft q B r

private theorem same_mark (ha : a ≠ 0) (he : r^5 = a^5) :
    sign a * sign r = 1 := by
  have hr : r ≠ 0 := fun e => pow_ne_zero 5 ha
    (he.symm.trans (by rw [e,zero_pow (by decide : 5 ≠ 0)]))
  rw [(sign_iff hr ha).mpr he]
  rcases alternatives ha with h|h <;> rw [h] <;> simp

private theorem different_mark (ha : a ≠ 0) (hr : r ≠ 0) (he : r^5 ≠ a^5) :
    sign a * sign r = -1 := by
  have hn : sign r ≠ sign a := fun h => he ((sign_iff hr ha).mp h)
  rcases alternatives ha with h|h <;> rcases alternatives hr with k|k <;>
    simp only [h,k] at hn ⊢ <;> simp_all

theorem gap_singletons (w : ChannelsAt q X Y C D A B) (p : Paint C D h a)
    (hr : r ∈ C ∪ D) (hn : r ≠ h ∨ r ∈ C ∩ D) :
    gap q a h A B r = 0 := by
  by_cases hi : r ∈ C ∩ D
  · obtain ⟨ha,hb⟩ := zeros_inter w.plus w.minus
    rw [gap,ha r hi,hb r hi,mul_zero,sub_zero]
  rcases Finset.mem_union.mp hr with hc|hd
  · have ht := w.plus r hc
    rw [ft_add,Pi.add_apply] at ht
    have he := p.pos r hc (fun e => hi (Finset.mem_inter.mpr ⟨hc,e⟩))
    rw [gap,different_mark p.unit (sub_ne_zero.mpr (hn.resolve_right hi)) he,
      neg_one_mul,eq_neg_of_add_eq_zero_left ht,sub_self]
  · have ht := w.minus r hd
    rw [ft_sub,Pi.sub_apply] at ht
    have he := p.neg r hd (fun e => hi (Finset.mem_inter.mpr ⟨e,hd⟩))
    rw [gap,same_mark p.unit he,one_mul]
    exact ht

theorem gap_centre (w : ChannelsAt q X Y C D A B) (hh : h ∈ C) :
    gap q a h A B h = -ft q B h := by
  have ht := w.plus h hh
  rw [ft_add,Pi.add_apply] at ht
  rw [gap,sub_self,sign_zero,mul_zero,zero_mul,sub_zero,eq_neg_of_add_eq_zero_left ht]

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
