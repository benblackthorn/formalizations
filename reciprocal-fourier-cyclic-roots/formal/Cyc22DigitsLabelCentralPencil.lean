module

public import Cyc22DigitsLabelCentralCut
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Coeff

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

/-- Bounded-degree signed interpolation pairs with a prescribed coefficient missing. -/
abbrev Pencil (C D : Keys) (a b : ℕ) : Prop :=
  ∀ k : ℕ, ∃ P Q : Polynomial F,
    P.degree < (a : WithBot ℕ) ∧ Q.degree < (b : WithBot ℕ) ∧
    (∀ x ∈ C, P.eval x = -Q.eval x) ∧ (∀ x ∈ D, P.eval x = Q.eval x) ∧
    Q ≠ 0 ∧ Q.coeff k = 0

theorem reflect {C D : Keys} {a b : ℕ} (h : Pencil C D a b) :
    Pencil D C a b := by
  intro k
  obtain ⟨P,Q,hp,hq,he,ho,hn,hk⟩ := h k
  refine ⟨P,-Q,hp,?_,?_,?_,neg_ne_zero.mpr hn,?_⟩
  · rw [Polynomial.degree_neg]
    exact hq
  · simpa only [Polynomial.eval_neg,neg_neg] using ho
  · simpa only [Polynomial.eval_neg] using he
  · change Polynomial.lcoeff F k (-Q) = 0
    rw [map_neg,Polynomial.lcoeff_apply,hk,neg_zero]

theorem survives {C D : Keys} {P Q : Polynomial F}
    (hp : P.degree < ((C ∪ D).card : WithBot ℕ))
    (he : ∀ x ∈ C, P.eval x = -Q.eval x) (ho : ∀ x ∈ D, P.eval x = Q.eval x)
    (hn : ¬(P = 0 ∧ Q = 0)) : Q ≠ 0 := by
  intro h
  apply hn
  refine ⟨Polynomial.eq_of_degrees_lt_of_eval_finset_eq (C ∪ D) hp ?_ ?_,h⟩
  · rw [Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · intro x hx
    rcases Finset.mem_union.mp hx with hc|hd
    · rw [he x hc,h,Polynomial.eval_zero,neg_zero]
    · rw [ho x hd,h]

/-- Only threshold ten enters, even though the actual matrix has
eleven rows. No converse is inferred from a zero in the residue field. -/
theorem leading_small {q : C22ProjectiveRoot} {U V : Shore}
    (S : Split (p := 11) U) (hk : (c22OrderedFourierMinor q U V).rank ≤ 9) :
    (leading V S).rank ≤ 9 := by
  by_contra hn
  obtain ⟨I,J,h⟩ := (Digits.rank_test (leading V S)).mp
    (show 10 ≤ (leading V S).rank by omega)
  have hv : 10 ≤ (c22OrderedFourierMinor q U V).rank := by
    rw [visible q V S (d := 10) (by decide) (by decide),read_visible V S q]
    refine ⟨I,J,?_⟩
    intro hz
    apply h
    rw [← chart_leading,← reduce.map_det_submatrix,hz,map_zero]
  omega

end C22Digits.Center

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
