module

public import Cyc22DigitsLabelCentralFlatNodes
import Mathlib.Data.Finset.SDiff
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open C22Digits.Center (field_zero on_overlap restrict_sum)
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {C D : Keys} {a b : ℕ} {P Q : Polynomial F}

/-- Testing at k costs k degrees, not k+1. The hole factor
costs exactly the number of missing keys. -/
theorem hole_sum (h : P.degree < (a : WithBot ℕ)) (ha : 0 < a)
    (H : Keys) (i : ℕ) (hi : i + (a + H.card) ≤ 10) :
    (∑ x : F, P.eval x * ((nodesAt H).eval x * x^i)) = 0 := by
  have hz := field_zero (node_product_degree h H) (by omega) i hi
  simpa only [Polynomial.eval_mul,mul_assoc] using hz

/-- Extract the minority quotient of the same physical relation.
At an overlapped key Q vanishes, while the hole polynomial
disposes of the off-domain terms in the complete field sum. -/
theorem weighted_tail (h : SignedTail C D a b)
    (hab : a+b = 11) (hba : b ≤ a)
    (hc : ((C ∪ D)ᶜ).card = (C ∩ D).card) (hd : (C ∩ D).card < b) :
    ∃ R : Polynomial F, R ≠ 0 ∧
      R.degree < ((b-(C ∩ D).card : ℕ) : WithBot ℕ) ∧
      ∀ i < b-(C ∩ D).card, (∑ x ∈ D \ C, R.eval x * (weightsAt C D x * x^i)) = 0 := by
  obtain ⟨P,Q,hp,hq,he,ho,hn⟩ := h
  have hov : ∀ x ∈ C ∩ D, Q.eval x = 0 := fun _ hx => on_overlap he ho hx
  obtain ⟨R,hR,hne,hdeg⟩ := node_quotient hq hn hov
  refine ⟨R,hne,hdeg,?_⟩
  intro i hi
  let H := (C ∪ D)ᶜ
  have hh : H.card = (C ∩ D).card := hc
  have hsum := restrict_sum he ho (fun x => (nodesAt H).eval x * x^i)
    (fun x hx => by
      have hx' : x ∈ H := Finset.mem_compl.mpr hx
      rw [node_value hx',zero_mul])
    (hole_sum hp (by omega) H i (by omega)) (hole_sum hq (by omega) H i (by omega))
  have hcut : (∑ x ∈ D \ C, Q.eval x * ((nodesAt H).eval x * x^i)) = 0 := by
    refine Eq.trans ?_ hsum
    refine Finset.sum_subset Finset.sdiff_subset ?_
    intro x hx hnot
    have hx' : x ∈ C := by
      by_contra hnc
      exact hnot (Finset.mem_sdiff.mpr ⟨hx,hnc⟩)
    rw [hov x (Finset.mem_inter.mpr ⟨hx',hx⟩),zero_mul]
  refine Eq.trans (Finset.sum_congr rfl ?_) hcut
  intro x _
  rw [hR,Polynomial.eval_mul,weightsAt]
  unfold H
  ring

/-- Weighted power sum over the keys in the second set outside the first. -/
@[expose] def momentAt (C D : Keys) (i : ℕ) : F :=
  ∑ x ∈ D \ C, weightsAt C D x * x^i

/-- A nonzero polynomial vector of length t annihilates the
Hankel matrix with entries momentAt C D (i+j). -/
abbrev HankelCut (C D : Keys) (t : ℕ) : Prop :=
  ∃ c : ℕ → F, (∃ j < t, c j ≠ 0) ∧
    ∀ i < t, (∑ j ∈ Finset.range t, c j * momentAt C D (i+j)) = 0

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
