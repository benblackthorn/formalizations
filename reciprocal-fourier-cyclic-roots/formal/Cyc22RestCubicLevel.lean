module

public import Cyc22RestCubicShort

/-! Six interpolation labels force the opposite triple to be a complete level. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed
open Legendre.Kary.Signed.C22PrimeNewton (BelowDegree bounded_roots)

attribute [local instance] primeFact

/-- Combination of two polynomials weighted by a cubic and its value at a point. -/
@[expose] noncomputable def delta (L M : Polynomial F) (u v w n : F) : Polynomial F :=
  Polynomial.C ((tri u v w).eval n) * (L+M) - Polynomial.C 2 * M * tri u v w

theorem delta_degree {L M : Polynomial F} (hl : BelowDegree L 6) (hm : BelowDegree M 3)
    (u v w n : F) : BelowDegree (delta L M u v w n) 6 := by
  have hl' : L.natDegree ≤ 5 := low_bound (n := 5) hl
  have hm' : M.natDegree ≤ 2 := low_bound (n := 2) hm
  have ha : (L+M).natDegree ≤ max L.natDegree M.natDegree := by
    apply Polynomial.natDegree_add_le
  have mul (P Q : Polynomial F) : (P*Q).natDegree ≤ P.natDegree+Q.natDegree := by
    apply Polynomial.natDegree_mul_le
  right
  unfold delta
  refine Nat.lt_succ_of_le ((Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_))
  · refine (mul _ _).trans ?_
    rw [Polynomial.natDegree_C, zero_add]
    exact ha.trans (max_le hl' (le_trans hm' (by decide : 2 ≤ 5)))
  · refine (mul _ _).trans ?_
    have hc := mul (Polynomial.C (2:F)) M
    rw [Polynomial.natDegree_C, zero_add] at hc
    exact Nat.add_le_add (hc.trans hm') (tri_degree u v w)

theorem tri_at (u v w x : F) : (tri u v w).eval x = (x-u)*(x-v)*(x-w) := by
  simp [tri]

theorem tri_zero {u v w x : F} : (tri u v w).eval x = 0 ↔ x ∈ ({u,v,w} : Keys) := by
  rw [tri_at]
  simp only [mul_eq_zero, sub_eq_zero, Finset.mem_insert, Finset.mem_singleton]
  exact or_assoc

theorem triple_level {A B : Keys} {L M : Polynomial F} {u v w n : F}
    (ha : A.card = 5) (hc : (A ∩ B).card = 2) (he : A \ B = {u,v,w}) (hn : n ∈ B \ A)
    (hl : BelowDegree L 6) (hm : BelowDegree M 3) (hlive : M ≠ 0)
    (hp : ∀ i ∈ A, L.eval i + M.eval i = 0) (hg : ∀ i ∈ B, L.eval i - M.eval i = 0) :
    ∀ i ∈ B \ A, (tri u v w).eval i = (tri u v w).eval n := by
  obtain ⟨hz, hv⟩ := short_live hc hm hlive hp hg
  have hsize : 6 ≤ (insert n A).card := by
    rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hn).2, ha]
  have hd : delta L M u v w n = 0 := by
    refine bounded_roots (delta_degree hl hm u v w n) hsize ?_
    intro x hx
    simp only [delta, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_add]
    rcases Finset.mem_insert.mp hx with hnx | hu
    · subst x
      rw [sub_eq_zero.mp (hg n (Finset.mem_sdiff.mp hn).1)]
      ring
    · rw [hp x hu, mul_zero]
      by_cases hb : x ∈ B
      · rw [hz x (Finset.mem_inter.mpr ⟨hu,hb⟩), mul_zero, zero_mul, sub_zero]
      · have hnz : x ∈ A \ B := Finset.mem_sdiff.mpr ⟨hu,hb⟩
        rw [he] at hnz
        rw [tri_zero.mpr hnz, mul_zero, sub_zero]
  intro i hi
  have eq := congrArg (Polynomial.eval i) hd
  simp only [delta, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_add, Polynomial.eval_zero] at eq
  rw [sub_eq_zero.mp (hg i (Finset.mem_sdiff.mp hi).1)] at eq
  apply mul_left_cancel₀ (mul_ne_zero (by decide : (2:F) ≠ 0) (hv i hi))
  exact (sub_eq_zero.mp eq).symm.trans (by ring)

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
