module

public import Cyc22BandEight64NoHoleCommonQuadratic
public import Cyc22BandSevenMajorityFiveRelation
import Mathlib.Algebra.Polynomial.Degree.Support

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open Polynomial
open scoped BandEight

local notation "F₁₁" => ZMod 11

noncomputable section

/-- The value of the actual monic quartet at the three short keys
must be affine-linear. No division by a value at a repeated key. -/
@[expose] def onLine (P : Finset F₁₁) (x y z : F₁₁) : F₁₁ :=
  (∏ u ∈ P, (x-u))*(y-z) + (∏ u ∈ P, (y-u))*(z-x) + (∏ u ∈ P, (z-u))*(x-y)

private theorem multiple {P : Finset F₁₁} (hP : P.card = 4)
    {G : F₁₁[X]} (degreeG : G.natDegree ≤ 4) (live : G ≠ 0)
    (roots : ∀ x ∈ P, G.eval x = 0) :
    ∃ c : F₁₁, c ≠ 0 ∧ G = (∏ u ∈ P, (X - C u)) * C c := by
  have hd : (∏ u ∈ P,(X-C u)) ∣ G := by
    refine Finset.prod_dvd_of_coprime (fun a _ b _ h => ?_) fun a ha => ?_
    · exact pairwise_coprime_X_sub_C (s := id) Function.injective_id h
    · simpa [roots a ha] using X_sub_C_dvd_sub_C_eval (p := G) (a := a)
  obtain ⟨Q,hQ⟩ := hd
  have prod_ne : (∏ u ∈ P, (X-C u)) * Q ≠ (0 : F₁₁[X]) := by rw [← hQ]; exact live
  have ne := mul_ne_zero_iff.mp prod_ne
  have bound : Q.natDegree < 1 := by
    have deg : (∏ u ∈ P, (X-C u)).natDegree = 4 := by simp [hP]
    rw [hQ,natDegree_mul ne.1 ne.2,deg] at degreeG
    omega
  have constant : Q = C (Q.coeff 0) := by
    conv_lhs => rw [Q.as_sum_range_C_mul_X_pow' bound]
    simp
  refine ⟨Q.coeff 0,?_,?_⟩
  · intro h
    exact ne.2 (by simpa [h] using constant)
  · rw [hQ,← constant]

export Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
  (linear_form)

theorem onLine_of_leading (b : Fin 7 → ℕ) (hp : (posKeys b).card = 4)
    (hn : (negKeys b).card = 3) (hz : (leading b).det = 0)
    {x y z : F₁₁} (hx : x ∈ negKeys b) (hy : y ∈ negKeys b) (hs : z ∈ negKeys b) :
    onLine (posKeys b) x y z = 0 := by
  obtain ⟨G,W,g4,w1,p,n,live⟩ := signed_pair b hz
  have nz : G ≠ 0 := by
    intro h
    rw [h,zero_add] at n
    exact live h (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' W (negKeys b) n
      (by omega))
  obtain ⟨c,ne,form⟩ := multiple hp g4 nz p
  have equation (t : F₁₁) (ht : t ∈ negKeys b) :
      (∏ u ∈ posKeys b, (t-u))*c + (W.coeff 1*t+W.coeff 0) = 0 := by
    have h := n t ht
    rw [form,linear_form W w1] at h
    simpa only [eval_add,eval_mul,eval_prod,eval_sub,eval_X,eval_C] using h
  apply mul_right_cancel₀ ne
  unfold onLine
  linear_combination (y-z)*equation x hx + (z-x)*equation y hy + (x-y)*equation z hs

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
