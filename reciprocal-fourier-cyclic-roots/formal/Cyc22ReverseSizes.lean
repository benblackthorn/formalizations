module

public import Cyc22PaleyAdjacentInput
public import Cyc22SquareFullCounts
public import Cyc22SquareSlack
public import Cyc22SquareKeys
public import Cyc22PaleySixFieldPascal
import Cyc22SquareIncidence
import Cyc22CenteredStrictCut
import Cyc22SquareNullity
import Mathlib.Algebra.Polynomial.Roots

/-! The literal reverse filter and the only three possible size pairs. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

open Polynomial
open Legendre.Kary.Signed.C22PrimeNewton (BelowDegree)

variable {U V : Shore} {q : C22ProjectiveRoot}

theorem reverse_iff :
    (U,V) ∈ ((other q).filter fun p => ¬ 6 < majority p.1) ↔
      (U,V) ∈ positiveSites q 9 10 ∧ majority U = 5 := by
  rw [other, Finset.mem_filter, Finset.mem_filter]
  constructor
  · rintro ⟨⟨p,h₁⟩,h₂⟩
    refine ⟨p, ?_⟩
    rw [positiveSites, Finset.mem_filter] at p
    have hu : U.card = 9 := (mem_shape.mp p.1).1
    have hs := key_total U
    have hm := key_majority U
    change majority U ≠ 6 at h₁
    change ¬ 6 < majority U at h₂
    omega
  rintro ⟨p,h⟩
  exact ⟨⟨p, by change majority U ≠ 6; omega⟩, by change ¬ 6 < majority U; omega⟩

theorem below_nat {P : Polynomial F} {n : ℕ} (hn : 0 < n)
    (hp : BelowDegree P n) : P.natDegree < n := by
  rcases hp with h | h
  · rw [h, natDegree_zero]; exact hn
  exact h

private theorem lower {M N : Finset F} (hc : M.card + N.card = 10)
    (h : SixField.Fault 5 4 M N) : 7 ≤ max M.card N.card := by
  obtain ⟨A,B,ha,hb,hne,hm,hn⟩ := h
  have da := below_nat (by decide) ha
  have db := below_nat (by decide) hb
  have h₂ : (2 : F) ≠ 0 := by decide
  by_contra bad
  apply hne
  by_cases h₀ : 5 ≤ M.card
  · have h₁ : A+B = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ M
      (fun x hx => by rw [eval_add]; exact hm x hx)
      ((natDegree_add_le A B).trans_lt (by omega))
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' B N _ (by omega)
    intro x hx
    have hp := congrArg (eval x) h₁
    rw [eval_add, eval_zero, sub_eq_zero.mp (hn x hx), ← two_mul] at hp
    exact (mul_eq_zero.mp hp).resolve_left h₂
  have h₁ : A-B = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ N
    (fun x hx => by rw [eval_sub]; exact hn x hx)
    ((natDegree_sub_le A B).trans_lt (by omega))
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' B M _ (by omega)
  intro x hx
  have hp := congrArg (eval x) h₁
  rw [eval_sub, eval_zero] at hp
  have he := hm x hx
  rw [sub_eq_zero.mp hp, ← two_mul] at he
  exact (mul_eq_zero.mp he).resolve_left h₂

theorem shape_and_rank (hp : (U,V) ∈ positiveSites q 9 10) :
    U.card = 9 ∧ V.card = 10 ∧ Fits (U,V) ∧
      (c22OrderedFourierMinor q U V).rank < U.card := by
  rw [positiveSites, Finset.mem_filter] at hp
  have hs := mem_shape.mp hp.1
  refine ⟨hs.1,hs.2,hp.2.1,?_⟩
  have h := hp.2.2
  simp only [loss_sites] at h
  change 0 < (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) at h
  omega

theorem size_cases (hp : (U,V) ∈ positiveSites q 9 10) (hm : majority U = 5) :
    (majority V = 8 ∧ doubles U = 0) ∨
    (majority V = 7 ∧ doubles U = 0) ∨ (majority V = 7 ∧ doubles U = 1) := by
  obtain ⟨hu,hv,hf,hr⟩ := shape_and_rank hp
  have hs : majority V + doubles U < U.card :=
    EvenCenter.Upper.strict_physical q (U,V) hf hr
  have hc := (key_total V).trans hv
  have h₀ := key_sizes V
  have hk : 5 ≤ (keys V 0 ∪ keys V 1).card := by
    have h : majority U + doubles V ≤ V.card := hf.1
    omega
  have ha := lower hc
    (SixField.actual_fault (a := 5) (b := 4) (by omega) hm.symm (by decide) hk hr)
  rw [key_majority] at ha
  omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse

end
