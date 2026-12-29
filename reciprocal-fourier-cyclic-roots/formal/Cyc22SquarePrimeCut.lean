module

public import Cyc22SquareKeys
public import Cyc22PrimeSupport
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.C22PrimeNewton (fourierEval supportSites prime_fourier_support_bound)

noncomputable section

/-- Complex-valued signal on the eleven residues. -/
abbrev Signal := ZMod 11 → ℂ
/-- All nonzero entries of the signal lie in the selected subset. -/
abbrev Within (X : Keys) (A : Signal) : Prop := ∀ i, A i ≠ 0 → i ∈ X
/-- The signal vanishes on the selected residues. -/
abbrev Zeros (C : Keys) (A : Signal) : Prop := ∀ i ∈ C, A i = 0
/-- Fourier transform at the eleventh root associated to the chosen projective root. -/
abbrev ft (q : C22ProjectiveRoot) := fourierEval (c22ActualCRTPrimeRoot q)

theorem prime_cut {q : C22ProjectiveRoot} {X C : Keys} {A : Signal}
    (hx : Within X A) (hc : Zeros C (ft q A)) (h : X.card ≤ C.card) :
    A = 0 := by
  classical
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  funext i
  change A i = 0
  by_contra hi
  have h₁ := prime_fourier_support_bound (c22ActualCRTPrimeRoot_isPrimitiveRoot q)
    A ⟨i,hi⟩
  have hs : supportSites A ⊆ X := by
    intro j hj
    exact hx j (Finset.mem_filter.mp hj).2
  have hd : Disjoint (supportSites (ft q A)) C := by
    refine Finset.disjoint_left.mpr ?_
    intro j hj hj'
    exact (Finset.mem_filter.mp hj).2 (hc j hj')
  have h₂ := Finset.card_le_card hs
  have h₃ := (supportSites (ft q A) ∪ C).card_le_univ
  rw [Finset.card_union_of_disjoint hd, ZMod.card] at h₃
  change 12 ≤ (supportSites A).card + (supportSites (ft q A)).card at h₁
  omega

theorem ft_add (q : C22ProjectiveRoot) (A B : Signal) :
    ft q (A+B) = ft q A + ft q B := by
  funext r
  simp only [ft,fourierEval,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem ft_sub (q : C22ProjectiveRoot) (A B : Signal) :
    ft q (A-B) = ft q A - ft q B := by
  funext r
  simp only [ft,fourierEval,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

theorem ft_zero (q : C22ProjectiveRoot) : ft q 0 = 0 := by
  funext r
  simp only [ft,fourierEval,Pi.zero_apply,zero_mul,Finset.sum_const_zero]

theorem split_zero {a b : ℂ} (hp : a + b = 0) (hm : a - b = 0) : a = 0 ∧ b = 0 := by
  have he := sub_eq_zero.mp hm
  rw [he,← two_mul] at hp
  have hb : b = 0 := (mul_eq_zero.mp hp).resolve_left two_ne_zero
  exact ⟨he.trans hb,hb⟩

theorem both_zero {A B : Signal} (hp : A+B = 0) (hm : A-B = 0) : A = 0 ∧ B = 0 := by
  have h (i : ZMod 11) : A i = 0 ∧ B i = 0 := split_zero (congrFun hp i) (congrFun hm i)
  exact ⟨funext (fun i => (h i).1),funext (fun i => (h i).2)⟩

/-- Output doubles kill each separate input parity transform. -/
theorem zeros_inter {q : C22ProjectiveRoot} {C D : Keys} {A B : Signal}
    (hp : Zeros C (ft q (A+B))) (hm : Zeros D (ft q (A-B))) :
    Zeros (C ∩ D) (ft q A) ∧ Zeros (C ∩ D) (ft q B) := by
  rw [ft_add] at hp
  rw [ft_sub] at hm
  have h (i : ZMod 11) (hi : i ∈ C ∩ D) : ft q A i = 0 ∧ ft q B i = 0 :=
    split_zero (hp i (Finset.mem_inter.mp hi).1) (hm i (Finset.mem_inter.mp hi).2)
  exact ⟨fun i hi => (h i hi).1,fun i hi => (h i hi).2⟩

theorem zero_if_one_slice {q : C22ProjectiveRoot} {X Y C D : Keys} {A B : Signal}
    (hx : Within X A) (hy : Within Y B)
    (hp : Zeros C (ft q (A+B))) (hm : Zeros D (ft q (A-B)))
    (h₀ : max X.card Y.card ≤ (C ∪ D).card)
    (hz : A = 0 ∨ B = 0) : A = 0 ∧ B = 0 := by
  rw [ft_add] at hp
  rw [ft_sub] at hm
  rcases hz with ha | hb
  · rw [ha,ft_zero,zero_add] at hp
    rw [ha,ft_zero,zero_sub] at hm
    refine ⟨ha,prime_cut (q := q) (C := C ∪ D) hy ?_ ((le_max_right _ _).trans h₀)⟩
    intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · exact hp i h
    · exact neg_eq_zero.mp (hm i h)
  · rw [hb,ft_zero,add_zero] at hp
    rw [hb,ft_zero,sub_zero] at hm
    refine ⟨prime_cut (q := q) (C := C ∪ D) hx ?_ ((le_max_left _ _).trans h₀),hb⟩
    intro i hi
    exact (Finset.mem_union.mp hi).elim (hp i) (hm i)

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
