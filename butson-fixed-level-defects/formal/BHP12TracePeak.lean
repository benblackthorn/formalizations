module

public import BHP12ExceptionalLetter
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.GroupWithZero


public section

/- Sum over distinct actions, not their word presentations. A map on
   these labels already has a strict trace peak at the identity. -/
noncomputable section
namespace Butson.DirectionLaw.Exceptional.PowerTrace
open Filter
open scoped Topology

/-- Number of individual mode labels fixed by a transformation. -/
@[expose] def hits (f : Slot → Slot) : ℕ := (Finset.univ.filter (fun x => f x = x)).card

theorem peak (f : Slot → Slot) : hits f ≤ 625 ∧ (hits f = 625 ↔ f = id) := by
  have m : (Finset.univ : Finset Slot).card = 625 := by
    rw [Finset.card_univ]
    change Fintype.card (Fin 5 × Fin 5 × Fin 5 × Fin 5) = 625
    simp only [Fintype.card_prod, Fintype.card_fin]
  unfold hits
  rw [← m]
  refine ⟨Finset.card_filter_le _ _, ?_⟩
  rw [Finset.card_filter_eq_iff]
  exact ⟨fun h => funext (fun x => h x (Finset.mem_univ x)), fun h x _ => congrFun h x⟩

/-- Sum of powered fixed-point counts over the finite set of transformations. -/
@[expose] def mass (S : Set (Slot → Slot)) (r : ℕ) : ℝ := by
  classical
  letI : Fintype S := Fintype.ofFinite S
  exact ∑ p : S, (hits p.val : ℝ) ^ r

/-- Dimension at each tensor exponent equals the mean of the corresponding fixed-point powers. -/
@[expose] def Traces (S : Set (Slot → Slot)) (D : ℕ → ℕ) : Prop :=
  ∀ r, (D r : ℝ) = mass S r / (Nat.card S : ℝ)

theorem mass_limit (S : Set (Slot → Slot)) (hi : id ∈ S) :
    Tendsto (fun r : ℕ => mass S r / (625 : ℝ)^r) atTop (𝓝 1) := by
  classical
  let : Fintype S := Fintype.ofFinite S
  let e : S := ⟨id, hi⟩
  have single (p : S) :
      Tendsto (fun r : ℕ => ((hits p.val : ℝ) / 625)^r) atTop
        (𝓝 (if p = e then (1 : ℝ) else 0)) := by
    by_cases he : p = e
    · rw [ite_eq_left he]
      have h : hits p.val = 625 := (peak p.val).2.mpr (congrArg Subtype.val he)
      have c : (hits p.val : ℝ) / 625 = 1 := by norm_num [h]
      simp only [c, one_pow]
      exact tendsto_const_nhds
    · rw [ite_eq_right he]
      have h : hits p.val < 625 := lt_of_le_of_ne (peak p.val).1
        (fun k => he (Subtype.ext ((peak p.val).2.mp k)))
      apply tendsto_pow_atTop_nhds_zero_of_lt_one
      · positivity
      · apply (div_lt_iff₀ (by norm_num : (0 : ℝ) < 625)).mpr
        rw [one_mul]
        exact_mod_cast h
  have total := tendsto_finsetSum
    (f := fun p : S => fun r : ℕ => ((hits p.val : ℝ) / 625)^r)
    (a := fun p : S => if p = e then (1 : ℝ) else 0)
    (x := (atTop : Filter ℕ)) Finset.univ (fun p _ => single p)
  have one : (∑ p : S, if p = e then (1 : ℝ) else 0) = 1 :=
    Fintype.sum_ite_eq' e (fun _ => (1 : ℝ))
  rw [one] at total
  change Tendsto (fun r : ℕ => (∑ p : S, (hits p.val : ℝ)^r) / (625 : ℝ)^r) _ _
  simpa only [div_pow, Finset.sum_div] using total

theorem trace_limit {S : Set (Slot → Slot)} {D : ℕ → ℕ} (hi : id ∈ S) (h : Traces S D) :
    Tendsto (fun r : ℕ => (D r : ℝ) / (625 : ℝ)^r) atTop (𝓝 (1 / (Nat.card S : ℝ))) := by
  refine Tendsto.congr' ?_ ((mass_limit S hi).div_const (Nat.card S : ℝ))
  apply Eventually.of_forall
  intro r
  change mass S r / (625 : ℝ)^r / (Nat.card S : ℝ) = (D r : ℝ) / (625 : ℝ)^r
  rw [h r]
  ring

end Butson.DirectionLaw.Exceptional.PowerTrace
