module

import BHP6DitaReal

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod

public section

/- No chosen argument or logarithm. The failure of the skew part
   to be additive is an exact product of three small differences. -/
namespace Butson.TensorScale

open scoped ComplexConjugate

/-- Twice the imaginary component of a complex number, including its factor of `i`. -/
@[expose] noncomputable def skew (u : ℂ) := u - conj u

open BHP6.Dita renaming norm_unit → norm_cancel

theorem skew_defect {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    skew u + skew v - skew (u*v) = (u-1)*(v-1)*(conj (u*v)-1) := by
  unfold skew
  rw [map_mul]
  calc
    _ = (u*conj u)*(v*conj v) - (u*conj u)*conj v - (v*conj v)*conj u +
        conj u*conj v - u*v + u + v - 1 := by
      rw [norm_cancel hu,norm_cancel hv]; ring
    _ = _ := by ring

variable {ι : Type*}

theorem prefix_step (s : Finset ι) (v : ι → ℂ) (hu : ∀ i, ‖v i‖ = 1)
    {R : ℝ} (hr : 0 ≤ R) (hd : ∀ i, ‖v i - 1‖ ≤ R) :
    ‖∏ i ∈ s, v i‖ = 1 ∧
    ‖(∏ i ∈ s, v i) - 1‖ ≤ (s.card : ℝ)*R ∧
    ‖(∑ i ∈ s, skew (v i)) - skew (∏ i ∈ s, v i)‖ ≤ (s.card : ℝ)^3 * R^3 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [skew]
  | @insert i s hi ih =>
    obtain ⟨hp,dist,prior⟩ := ih
    let p := ∏ j ∈ s, v j
    let t := (s.card : ℝ)
    have t0 : 0 ≤ t := Nat.cast_nonneg _
    have step : ‖v i*p - 1‖ ≤ (t+1)*R := by
      calc
        _ = ‖(v i - 1)*p + (p-1)‖ := by congr 1; ring
        _ ≤ ‖(v i - 1)*p‖ + ‖p-1‖ := norm_add_le _ _
        _ ≤ R + t*R := by
          rw [norm_mul,show ‖p‖ = 1 from hp,mul_one]
          exact add_le_add (hd i) dist
        _ = _ := by ring
    have error : ‖skew (v i) + skew p - skew (v i*p)‖ ≤ R*(t*R)*((t+1)*R) := by
      have adj : ‖conj (v i*p) - 1‖ = ‖v i*p-1‖ := by
        rw [← Complex.norm_conj (v i*p-1),map_sub,map_one]
      rw [skew_defect (hu i) (show ‖p‖ = 1 from hp),norm_mul,norm_mul,adj]
      exact mul_le_mul (mul_le_mul (hd i) dist (norm_nonneg _) hr) step
        (norm_nonneg _) (by positivity)
    rw [Finset.prod_insert hi, Finset.sum_insert hi,Finset.card_insert_of_notMem hi,
      Nat.cast_add,Nat.cast_one]
    refine ⟨?_,step,?_⟩
    · rw [norm_mul,hu,hp,one_mul]
    calc
      _ = ‖(skew (v i) + skew p - skew (v i*p)) +
          ((∑ j ∈ s, skew (v j)) - skew p)‖ := by
        dsimp only [p]; congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ R*(t*R)*((t+1)*R) + t^3 * R^3 := add_le_add error prior
      _ = (t+1)^3 * R^3 - (2*t^2 + 2*t + 1)*R^3 := by ring
      _ ≤ _ := sub_le_self _ (by positivity)

theorem total_skew [Fintype ι] (v : ι → ℂ) (hu : ∀ i, ‖v i‖ = 1)
    {q : ℕ} (hq : 0 < q) {z : ℂ} (mean : ∑ i, v i = (Fintype.card ι : ℂ)*z)
    (order : (∏ i, v i)^q = 1) (hn : 0 < Fintype.card ι)
    {R : ℝ} (hr : 0 ≤ R) (hd : ∀ i, ‖v i - 1‖ ≤ R) :
    ‖skew z‖ ≤ ((q : ℝ)*(Fintype.card ι : ℝ))^3 * R^3 := by
  let f : Fin q × ι → ℂ := fun x => v x.2
  have prod : (∏ j, f j) = 1 := by
    rw [Fintype.prod_prod_type]
    simp only [f,Finset.prod_const,Finset.card_univ,Fintype.card_fin,order]
  have row : (∑ i, skew (v i)) = (Fintype.card ι : ℂ) * skew z := by
    unfold skew
    rw [Finset.sum_sub_distrib,← map_sum,mean,map_mul,Complex.conj_natCast,mul_sub]
  have sum : (∑ j, skew (f j)) = (q : ℂ) * ((Fintype.card ι : ℂ) * skew z) := by
    rw [Fintype.sum_prod_type]
    simp only [f,row,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have e := (prefix_step Finset.univ f (fun j => hu j.2) hr (fun j => hd j.2)).2.2
  have zero : skew 1 = 0 := by simp [skew]
  rw [prod,zero,sub_zero,sum,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast,
    Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at e
  have q1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q from hq)
  have n1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (show 1 ≤ Fintype.card ι from hn)
  exact (le_mul_of_one_le_left (norm_nonneg _) n1).trans
    ((le_mul_of_one_le_left (by positivity) q1).trans e)

end Butson.TensorScale
