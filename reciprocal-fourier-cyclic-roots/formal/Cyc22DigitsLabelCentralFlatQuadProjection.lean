module

public import Cyc22DigitsLabelCentralFlatQuadPeel
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Unwind

variable {q : C22ProjectiveRoot} {a b : CoeffRow} {n i : ℕ}

variable {y t : Quartet} {A B : Signal} {u v r d : F} {N : Keys}
  {l m : Four ℤ} {z : Four ℂ}

/-- Channel conditions for the marked border of the quartet pair. -/
abbrev Border (q : C22ProjectiveRoot) (u v : F) (N : Keys)
    (y t : Quartet) (A B : Signal) :=
  ChannelsAt q (positions t)ᶜ (positions y) (bright v N) (dark u N) A B

theorem projected_active (ht : Separated t) (hy : Separated y) (hn : Marks u v N)
    (w : Border q u v N y t A B) :
    placed4 q u y B ≠ 0 := by
  intro he
  have hb : B = 0 := by
    funext x
    change B x = 0
    by_contra hn
    apply mul_ne_zero (capWave_ne q (u*x)) hn
    rcases Finset.mem_insert.mp (w.right x hn) with h₀|hk
    · rw [h₀]
      exact congrArg Prod.fst he
    have hh := congrArg Prod.snd he
    simp only [Sites,Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl|rfl
    · exact congrFun hh 0
    · exact congrFun hh 1
    exact congrFun hh 2
  apply w.nontrivial
  exact zero_if_one_slice w.left w.right w.plus w.minus (by
    rw [Finset.card_compl,ZMod.card,four_sites ht,four_sites hy,mark_cover hn]; decide) (.inr hb)

theorem projected_sum (hy : Separated y) (hn : Marks u v N)
    (w : Border q u v N y t A B) : total4 (placed4 q u y B) = 0 := by
  have hplus := w.plus u (Finset.mem_compl.mpr fun h =>
    hn.un ((Finset.mem_insert.mp h).resolve_left hn.apart))
  have hminus := w.minus u (Finset.mem_insert_self _ _)
  rw [ft_add,Pi.add_apply] at hplus
  rw [ft_sub,Pi.sub_apply] at hminus
  rw [← train_center4 q u y,placed4_train q u hy w.right]
  rw [sub_eq_zero.mp hminus,← two_mul] at hplus
  exact (mul_eq_zero.mp hplus).resolve_left (by norm_num)

theorem omit_tone (q : C22ProjectiveRoot) (A : Signal) (v x : F) (hz : A x = 0) :
    (∑ s : F, ft q A s * capWave q ((v-s)*x)) = 0 := by
  have he (s : F) : capWave q ((v-s)*x) =
      capWave q (-(s*x)) * capWave q (v*x) := by
    rw [← capWave_add,show (v-s)*x = -(s*x)+v*x by ring]
  simp only [he,← mul_assoc,← Finset.sum_mul]
  change synth q (ft q A) x * _ = 0
  rw [synth_ft,hz,mul_zero,zero_mul]

theorem projected_pair (w : Border q u v N y t A B) (s : F) (hs : s ≠ v) :
    dye N s * ft q B s = -ft q A s := by
  rw [dye_tint,CentralFold.tint]
  by_cases h : s ∈ N
  · have hh := w.minus s (Finset.mem_insert.mpr (.inr h))
    rw [ft_sub,Pi.sub_apply] at hh
    rw [ite_eq_left h,sub_eq_zero.mp hh]
  have hh := w.plus s (Finset.mem_compl.mpr (fun e => h ((Finset.mem_insert.mp e).resolve_left hs)))
  rw [ft_add,Pi.add_apply] at hh
  rw [ite_eq_right h]
  exact eq_neg_of_add_eq_zero_right hh

end Unwind

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
