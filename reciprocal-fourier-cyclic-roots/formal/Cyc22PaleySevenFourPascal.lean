module

public import Cyc22PaleySevenProjection

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField.FourRow

open SixField

theorem select_square {V : Shore} (hv : V.card = 8) (hm : majority V = 6)
    (a b : ℕ) (hs : a+b = 7) (ha : a ≤ 6) (hb : b ≤ 2) :
    ∃ W ⊆ V, W.card = 7 ∧ majority W = a := by
  have ht := key_total V
  have hk := key_majority V
  obtain ⟨e,o,h₀,h₁,he,ho⟩ : ∃ e o, e ≤ (keys V 0).card ∧ o ≤ (keys V 1).card ∧
      e+o = 7 ∧ max e o = a := by
    by_cases h : (keys V 0).card = 6
    · exact ⟨a,b,by omega,by omega,hs,by omega⟩
    · exact ⟨b,a,by omega,by omega,by omega,by omega⟩
  obtain ⟨E,hE,hc⟩ := Finset.exists_subset_card_eq h₀
  obtain ⟨O,hO,hd⟩ := Finset.exists_subset_card_eq h₁
  refine ⟨pack E O,?_,?_,?_⟩
  · have hw : pack E O ⊆ pack (keys V 0) (keys V 1) :=
      pack_sub (by rw [pack_even]; exact hE) (by rw [pack_odd]; exact hO)
    rwa [pack_keys] at hw
  · rw [pack_size,hc,hd,he]
  · rw [← key_majority,pack_even,pack_odd,hc,hd,ho]

theorem transposed {q : C22ProjectiveRoot} {U V : Shore}
    (hv : V.card = 8) (hm : majority V = 6)
    (hu : (keys U 0 ∪ keys U 1).card = 7)
    (hr : (c22OrderedFourierMinor q U V).rank < 7)
    (a b : ℕ) (hs : a+b = 7) (ha : a ≤ 6) (hb : b ≤ 2) :
    Fault a b (keys U 0) (keys U 1) := by
  obtain ⟨W,hw,hc,hd⟩ := select_square hv hm a b hs ha hb
  have ht := submask_rank q hw (Finset.Subset.refl U)
  rw [c22OrderedFourierMinor_rank_swap q U V] at ht
  exact actual_fault (q := q) (U := W) (V := U) (by omega) hd.symm (by omega)
    (by omega) (by omega)

open Legendre.Kary.Signed.C22PrimeNewton (BelowDegree bounded_roots)

/-- The second actual square rules out a quintic of exact degree five.
Its smaller block is a nonzero polynomial of degree at most one. -/
theorem double_face {P N : Keys} (hp : 0 < P.card) (hs : 7 ≤ (P ∪ N).card)
    (f : Fault 6 1 P N) (g : Fault 5 2 P N) : Face 5 P N := by
  obtain ⟨A,ha,t,ht,hp',hn'⟩ := degree_five_face hp f
  obtain ⟨B,D,hb,hd,hd',h₁,h₂⟩ := g
  have hb' := actual_degree hb (by decide)
  have he : (Polynomial.C (-t)*B).natDegree < 5 :=
    lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) hb'
  have hdeg : BelowDegree (A*D - Polynomial.C (-t)*B) 7 := by
    have h := (Polynomial.natDegree_mul_le (p := A) (q := D)).trans_lt
      (show A.natDegree+D.natDegree < 7 by
        have := actual_degree hd (by decide)
        omega)
    exact .inr ((Polynomial.natDegree_sub_le _ _).trans_lt (max_lt h (by omega)))
  have hz : A*D = Polynomial.C (-t)*B := by
    apply sub_eq_zero.mp
    apply bounded_roots hdeg hs
    intro x hx
    rw [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_C]
    rcases Finset.mem_union.mp hx with hx|hx
    · rw [hp' x hx,eq_neg_of_add_eq_zero_left (h₁ x hx),neg_mul_neg,sub_self]
    · rw [hn' x hx,sub_eq_zero.mp (h₂ x hx),sub_self]
  have hn : A ≠ 0 := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hp
    intro he'
    apply ht
    rw [← hp' x hx,he',Polynomial.eval_zero]
  rw [← hz,Polynomial.natDegree_mul hn hd'] at he
  exact ⟨A,by omega,t,ht,hp',hn'⟩

theorem prescribed {q : C22ProjectiveRoot} {U V : Shore}
    (p : (U,V) ∈ positiveSites q 7 8) (hm : majority U = 4) :
    majority V = 6 ∧ Face 5 (keys U 0) (keys U 1) := by
  obtain ⟨hu,hv⟩ : U.card = 7 ∧ V.card = 8 :=
    mem_shape.mp (Finset.mem_filter.mp p).1
  have hw := shapes p
  have hs := key_sizes U
  have ht := key_total U
  have hk := key_majority U
  have hg : (keys U 0 ∪ keys U 1).card = 7 := by omega
  have hc : majority V = 6 := by omega
  have hh := transposed (q := q) (U := U) hv hc hg
    ((ordered_rank p).trans_lt (by decide : 6 < 7))
  exact ⟨hc,double_face (by omega) hg.ge
    (hh 6 1 rfl (by decide) (by decide)) (hh 5 2 rfl (by decide) (by decide))⟩

end SevenField.FourRow

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
