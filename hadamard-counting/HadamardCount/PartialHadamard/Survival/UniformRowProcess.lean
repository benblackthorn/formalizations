/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

import HadamardCount.Statements.PartialHadamard
public import HadamardCount.PartialHadamard.Survival.StoppedProcess

/-!
# Uniform processes and the number of surviving sequences

A `UniformRowProcess` chooses each next element uniformly from a nonempty finite set of
choices while it continues. Suppose each set of choices at height `k < t` has at least
`ℓ_k > 0` elements. Each sequence of length `t` then has mass at most `∏_{k<t} ℓ_k⁻¹`.
The number of sequences from which the process continues at height `t` is at least
the surviving mass times `∏_{k<t} ℓ_k`.
-/

public section

namespace HadamardCount.PartialHadamard

open scoped BigOperators

variable {α : Type*} [Fintype α]

omit [Fintype α] in
theorem uniformJump_le_inv (U : UniformRowProcess α) {k : ℕ} {p : Path α k}
    (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hh : U.alive k p → ℓ ≤ ((U.choices k p).card : ℝ)) (x : α) :
    uniformJump U k p x ≤ 1 / ℓ := by
  by_cases h : U.alive k p ∧ x ∈ U.choices k p
  · rw [uniformJump, restrict_of_true h]
    exact one_div_le_one_div_of_le hℓ (hh h.1)
  · rw [uniformJump, restrict_of_false h]
    positivity

theorem uniform_mass_le_inv_product (U : UniformRowProcess α) (t : ℕ)
    (ℓ : ℕ → ℝ) (hℓ : ∀ k < t, 0 < ℓ k)
    (hbound : ∀ k < t, ∀ p : Path α k,
      U.alive k p → ℓ k ≤ ((U.choices k p).card : ℝ)) (p : Path α t) :
    mass U.stopped t p ≤ 1 / ∏ k ∈ Finset.range t, ℓ k := by
  induction t with
  | zero => simp [mass]
  | succ t ih =>
    have htail : mass U.stopped t (Fin.init p) ≤ 1 / ∏ k ∈ Finset.range t, ℓ k :=
      ih (fun k hk => hℓ k (by omega)) (fun k hk => hbound k (by omega)) (Fin.init p)
    have hjump := uniformJump_le_inv U (ℓ t) (hℓ t (by omega))
      (hbound t (by omega) (Fin.init p)) (p (Fin.last t))
    have hprod : 0 < ∏ k ∈ Finset.range t, ℓ k :=
      Finset.prod_pos (fun k hk => hℓ k (by
        have h := Finset.mem_range.mp hk
        omega))
    rw [Finset.prod_range_succ]
    calc
      mass U.stopped (t + 1) p =
          mass U.stopped t (Fin.init p) * uniformJump U t (Fin.init p) (p (Fin.last t)) :=
        rfl
      _ ≤ (1 / ∏ k ∈ Finset.range t, ℓ k) * (1 / ℓ t) :=
        mul_le_mul htail hjump (uniformJump_nonneg U t _ _) (by positivity)
      _ = _ := by ring

/-- The sequences of length `t` from which the process continues. -/
@[expose]
noncomputable def aliveFinset (K : StoppedProcess α) (t : ℕ) : Finset (Path α t) := by
  classical
  exact Finset.univ.filter (K.alive t)

theorem mem_aliveFinset (K : StoppedProcess α) (t : ℕ) (p : Path α t) :
    p ∈ aliveFinset K t ↔ K.alive t p := by
  classical
  simp [aliveFinset]

/-- If each set of choices at height `k < t` has at least `ℓ_k > 0` elements, the surviving mass
at height `t` times `∏_{k<t} ℓ_k` is at most the number of sequences of length `t` from
which the process continues. -/
theorem surviving_mul_extension_product_le_card (U : UniformRowProcess α) (t : ℕ)
    (ℓ : ℕ → ℝ) (hℓ : ∀ k < t, 0 < ℓ k)
    (hbound : ∀ k < t, ∀ p : Path α k,
      U.alive k p → ℓ k ≤ ((U.choices k p).card : ℝ)) :
    surviving U.stopped t * (∏ k ∈ Finset.range t, ℓ k) ≤
      ((aliveFinset U.stopped t).card : ℝ) := by
  classical
  have hp : 0 < ∏ k ∈ Finset.range t, ℓ k :=
    Finset.prod_pos (fun k hk => hℓ k (Finset.mem_range.mp hk))
  have hsurv :
      surviving U.stopped t ≤ ((aliveFinset U.stopped t).card : ℝ) /
        ∏ k ∈ Finset.range t, ℓ k := by
    unfold surviving
    simp only [restrict, ← Finset.sum_filter]
    change (∑ p ∈ aliveFinset U.stopped t, mass U.stopped t p) ≤ _
    calc
      (∑ p ∈ aliveFinset U.stopped t, mass U.stopped t p) ≤
          ∑ _ ∈ aliveFinset U.stopped t, (1 : ℝ) / ∏ k ∈ Finset.range t, ℓ k :=
        Finset.sum_le_sum (fun p _ => uniform_mass_le_inv_product U t ℓ hℓ hbound p)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  exact (le_div_iff₀ hp).mp hsurv

end HadamardCount.PartialHadamard
