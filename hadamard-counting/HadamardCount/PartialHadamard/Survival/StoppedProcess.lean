/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.PartialHadamard
import Mathlib.Analysis.Complex.Exponential

/-!
# Stopped processes on finite sequences

The jump weights of a valid process on a finite set are nonnegative. They sum to `1`
where the process continues and to `0` where it stops (`StoppedProcess.Valid`).
A uniform process with a nonempty set of choices where it continues is valid
(`UniformRowProcess.stopped_valid`). At each height the incoming mass splits into the mass
that survives and the mass that is lost. The masses lost up to height `t` and the mass
surviving at `t` sum to `1`. Markov's inequality and a union bound over finitely many
events bound the mass of an event.
-/

public section

namespace HadamardCount.PartialHadamard

open scoped BigOperators

/-- `restrict P a = a` when `P` holds. -/
@[simp] theorem restrict_of_true {P : Prop} (h : P) (a : ℝ) : restrict P a = a := by
  simp [restrict, h]

/-- `restrict P a = 0` when `P` fails. -/
@[simp] theorem restrict_of_false {P : Prop} (h : ¬ P) (a : ℝ) : restrict P a = 0 := by
  simp [restrict, h]

/-- `restrict P a ≥ 0` when `a ≥ 0`. -/
theorem restrict_nonneg {P : Prop} {a : ℝ} (ha : 0 ≤ a) : 0 ≤ restrict P a := by
  by_cases h : P <;> simp [h, ha]

theorem restrict_le_self {P : Prop} {a : ℝ} (ha : 0 ≤ a) : restrict P a ≤ a := by
  by_cases h : P <;> simp [h, ha]

variable {α : Type*} [Fintype α]

/-- The jump weights of `K` are nonnegative. They sum to `1` where `K` continues and
to `0` where it stops. -/
structure StoppedProcess.Valid (K : StoppedProcess α) : Prop where
  nonneg : ∀ k p x, 0 ≤ K.jump k p x
  total : ∀ k p, (∑ x, K.jump k p x) = restrict (K.alive k p) 1

omit [Fintype α] in
/-- The jump weights of a uniform process are nonnegative. -/
theorem uniformJump_nonneg (U : UniformRowProcess α) (k : ℕ) (p : Path α k) (x : α) :
    0 ≤ uniformJump U k p x :=
  restrict_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _))

/-- The jump weights of a uniform process whose sets of choices are nonempty where it
continues sum to `1` where it continues and to `0` elsewhere. -/
theorem uniformJump_total (U : UniformRowProcess α)
    (hU : ∀ k p, U.alive k p → (U.choices k p).Nonempty) (k : ℕ) (p : Path α k) :
    (∑ x, uniformJump U k p x) = restrict (U.alive k p) 1 := by
  classical
  by_cases h : U.alive k p
  · rw [restrict_of_true h]
    have hc : (0 : ℝ) < ((U.choices k p).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (hU k p h)
    simp only [uniformJump, restrict, h, true_and]
    rw [← Finset.sum_filter]
    simp [Finset.sum_const, nsmul_eq_mul, hc.ne']
  · simp [uniformJump, h]

/-- A uniform process whose sets of choices are nonempty where it continues is a valid
stopped process. -/
theorem UniformRowProcess.stopped_valid (U : UniformRowProcess α)
    (hU : ∀ k p, U.alive k p → (U.choices k p).Nonempty) : U.stopped.Valid :=
  ⟨uniformJump_nonneg U, uniformJump_total U hU⟩

theorem jump_eq_zero_of_dead (K : StoppedProcess α) (hK : K.Valid) {k : ℕ} {p : Path α k}
    (h : ¬ K.alive k p) (x : α) : K.jump k p x = 0 := by
  refine le_antisymm ?_ (hK.nonneg k p x)
  have hm : K.jump k p x ≤ ∑ y, K.jump k p y :=
    Finset.single_le_sum (fun y _ => hK.nonneg k p y) (Finset.mem_univ x)
  simpa [hK.total, h] using hm

theorem mass_nonneg (K : StoppedProcess α) (hK : K.Valid) (k : ℕ) (p : Path α k) :
    0 ≤ mass K k p := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    exact mul_nonneg (ih (Fin.init p)) (hK.nonneg k (Fin.init p) (p (Fin.last k)))

/-- A sequence of length `k + 1` as its first `k` elements and its last element. -/
@[expose]
def splitPath (k : ℕ) : Path α (k + 1) ≃ Path α k × α where
  toFun := fun p => (Fin.init p, p (Fin.last k))
  invFun := fun z => Fin.snoc z.1 z.2
  left_inv := fun p => Fin.snoc_init_self p
  right_inv := by
    rintro ⟨p, x⟩
    simp

/-- The expectation `∑_p mass(p) f(p)` over the sequences of length `k`. -/
@[expose]
noncomputable def expectation (K : StoppedProcess α) (k : ℕ) (f : Path α k → ℝ) : ℝ :=
  ∑ p, mass K k p * f p

theorem expectation_succ (K : StoppedProcess α) (k : ℕ) (f : Path α (k + 1) → ℝ) :
    expectation K (k + 1) f =
      ∑ p, mass K k p * ∑ x, K.jump k p x * f (Fin.snoc p x) := by
  classical
  unfold expectation
  calc
    (∑ p : Path α (k + 1), mass K (k + 1) p * f p) =
        ∑ z : Path α k × α, mass K k z.1 * (K.jump k z.1 z.2 * f (Fin.snoc z.1 z.2)) := by
      refine Fintype.sum_equiv (splitPath k) _ _ (fun p => ?_)
      simp [splitPath, mass, mul_assoc, Fin.snoc_init_self]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.mul_sum]

/-- The mass that reaches height `k`. -/
@[expose]
noncomputable def incoming (K : StoppedProcess α) (k : ℕ) : ℝ :=
  expectation K k (fun _ => 1)

/-- The mass at height `k` on the sequences from which the process continues. -/
@[expose]
noncomputable def surviving (K : StoppedProcess α) (k : ℕ) : ℝ :=
  ∑ p, restrict (K.alive k p) (mass K k p)

theorem incoming_zero (K : StoppedProcess α) : incoming K 0 = 1 := by
  unfold incoming expectation
  simp [mass]

theorem incoming_succ (K : StoppedProcess α) (hK : K.Valid) (k : ℕ) :
    incoming K (k + 1) = surviving K k := by
  rw [incoming, expectation_succ]
  unfold surviving
  refine Finset.sum_congr rfl (fun p _ => ?_)
  simp only [mul_one, hK.total]
  by_cases h : K.alive k p <;> simp [h]

theorem surviving_add_lost (K : StoppedProcess α) (k : ℕ) :
    surviving K k + lost K k = incoming K k := by
  unfold surviving lost incoming expectation
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  by_cases h : K.alive k p <;> simp [h]

theorem surviving_add_total_loss (K : StoppedProcess α) (hK : K.Valid) (t : ℕ) :
    surviving K t + ∑ k ∈ Finset.range (t + 1), lost K k = 1 := by
  induction t with
  | zero => simp [surviving_add_lost, incoming_zero]
  | succ t ih =>
    rw [Finset.sum_range_succ]
    linarith [surviving_add_lost K (t + 1), incoming_succ K hK t]

theorem expectation_nonneg (K : StoppedProcess α) (hK : K.Valid) (k : ℕ) (f : Path α k → ℝ)
    (hf : ∀ p, 0 ≤ f p) : 0 ≤ expectation K k f := by
  exact Finset.sum_nonneg (fun p _ => mul_nonneg (mass_nonneg K hK k p) (hf p))

/-- Markov's inequality: for `a ≥ 0`, the mass of the sequences of length `k` with `z < b` is
at most `e^(ab) · E[e^(-az)]`. -/
theorem exponential_markov (K : StoppedProcess α) (hK : K.Valid) (k : ℕ)
    (z : Path α k → ℝ) (b a : ℝ) (ha : 0 ≤ a) :
    (∑ p, restrict (z p < b) (mass K k p)) ≤
      Real.exp (a * b) * expectation K k (fun p => Real.exp (-a * z p)) := by
  unfold expectation
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun p _ => ?_)
  by_cases hp : z p < b
  · rw [restrict_of_true hp]
    have he : (1 : ℝ) ≤ Real.exp (a * b) * Real.exp (-a * z p) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      nlinarith [mul_nonneg ha (sub_nonneg.mpr hp.le)]
    calc
      mass K k p = mass K k p * 1 := (mul_one _).symm
      _ ≤ mass K k p * (Real.exp (a * b) * Real.exp (-a * z p)) :=
        mul_le_mul_of_nonneg_left he (mass_nonneg K hK k p)
      _ = _ := by ring
  · rw [restrict_of_false hp]
    exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg (mass_nonneg K hK k p) (Real.exp_nonneg _))

/-- Union bound: if every sequence of the event `P` lies in one of finitely many events, the
mass of `P` is at most the sum of their masses. -/
theorem finite_union_bound {β : Type*} (K : StoppedProcess α) (hK : K.Valid) (k : ℕ)
    (S : Finset β)
    (P : Path α k → Prop) (events : β → Path α k → Prop)
    (cover : ∀ p, P p → ∃ b ∈ S, events b p) :
    (∑ p, restrict (P p) (mass K k p)) ≤
      ∑ b ∈ S, ∑ p, restrict (events b p) (mass K k p) := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun p _ => ?_)
  by_cases hp : P p
  · obtain ⟨b, hb, he⟩ := cover p hp
    calc
      restrict (P p) (mass K k p) = restrict (events b p) (mass K k p) := by simp [hp, he]
      _ ≤ _ := Finset.single_le_sum (f := fun x => restrict (events x p) (mass K k p))
        (fun x _ => restrict_nonneg (P := events x p) (mass_nonneg K hK k p)) hb
  · rw [restrict_of_false hp]
    exact Finset.sum_nonneg (fun b _ => restrict_nonneg (mass_nonneg K hK k p))

end HadamardCount.PartialHadamard
