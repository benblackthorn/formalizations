module

public import ConductorDescent.Interval.Alphabet
import ConductorDescent.Boundary.Roots

/-!
# The operations defining cyclic classes

The adjoint interchanges the two sites of the lag after inverting them.
For a common unit power we pool the two rows before applying the field action.
-/

public section

namespace ConductorDescent

open Boundary

/-- Translation and the adjoint preserve the autocorrelation of a row.
A time automorphism acts on lags by the same automorphism. -/
theorem cyclic_lags :
  ∀ (k n : ℕ) [NeZero n], 0 < k → 1 < n →
    ∀ W : CyclicTime n → ℂ, IsRow k W → ∀ t : CyclicTime n,
      autocorrelation (fun x => star (W x⁻¹)) t = autocorrelation W t ∧
      (∀ u : CyclicTime n, autocorrelation (fun x => W (x * u)) t = autocorrelation W t) ∧
      ∀ σ : CyclicTime n ≃* CyclicTime n, autocorrelation (W ∘ σ) t = autocorrelation W (σ t) := by
  intro k n _ _ _ W _ t
  let f (x : CyclicTime n) := W x * star (W (x * t))
  refine ⟨?_, ?_, ?_⟩
  · let e := (Equiv.mulRight t).trans (Equiv.inv (CyclicTime n))
    refine Eq.trans ?_ (e.sum_comp f)
    apply Finset.sum_congr rfl
    intro x _
    have h : e x * t = x⁻¹ := by
      change (x * t)⁻¹ * t = x⁻¹
      rw [mul_inv, mul_assoc, inv_mul_cancel, mul_one]
    change star (W x⁻¹) * star (star (W (e x))) = W (e x) * star (W (e x * t))
    rw [h, star_star, mul_comm]
  · intro u
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulRight u) f)
    apply Finset.sum_congr rfl
    intro x _
    change W (x * u) * star (W (x * t * u)) = W (x * u) * star (W (x * u * t))
    rw [mul_right_comm x t u]
  · intro σ
    refine Eq.trans ?_ (σ.toEquiv.sum_comp fun x => W x * star (W (x * σ t)))
    simp only [autocorrelation, Function.comp_apply, map_mul]
    rfl

private theorem adjoint_row {k n : ℕ} {A : CyclicTime n → ℂ} (hA : IsRow k A) :
    IsRow k (fun x => star (A x⁻¹)) := by
  intro x
  change star (A x⁻¹) ^ k = 1
  rw [← star_pow, hA x⁻¹, star_one]

private theorem adjoint_sum {n : ℕ} [NeZero n] {A : CyclicTime n → ℂ}
    (s : rowSum A = -1) : rowSum (fun x => star (A x⁻¹)) = -1 := by
  have eq : (∑ i, A i⁻¹) = -1 := (Equiv.sum_comp (Equiv.inv _) A).trans s
  rw [rowSum, ← star_sum, eq, star_neg, star_one]

private theorem power_sum {k m n : ℕ} [NeZero n] {A : CyclicTime n → ℂ}
    (hk : 0 < k) (hm : m.Coprime k) (hA : IsRow k A) (s : rowSum A = -1) :
    rowSum (fun x => A x ^ m) = -1 := by
  simpa [rowSum] using Interval.sum_pow hk hm hA (s := -1) (by simpa using s)

private theorem power_lag {k m n : ℕ} [NeZero n] {A B : CyclicTime n → ℂ}
    (hk : 0 < k) (hm : m.Coprime k) (hA : IsRow k A) (hB : IsRow k B)
    (h : LagEquations A B) :
    LagEquations (fun x => A x ^ m) (fun x => B x ^ m) := by
  intro t ht
  let F (W : CyclicTime n → ℂ) (x : CyclicTime n) := W x * star (W (x * t))
  let T := Sum.elim (F A) (F B)
  have letters : IsRow k T := by
    rintro (x | x)
    · exact letter_product_star (hA x) (hA (x * t))
    · exact letter_product_star (hB x) (hB (x * t))
  have total : rowSum T = ((-2 : ℤ) : ℂ) := by
    simpa [T, F, rowSum, autocorrelation, Fintype.sum_sum_type] using h t ht
  simpa [T, F, autocorrelation, Fintype.sum_sum_type, mul_pow, star_pow] using
    Interval.sum_pow hk hm letters total

/-- Each operation defining a class of cyclic pairs preserves normalized pairs. -/
theorem cyclic_operations :
  ∀ (k n : ℕ) [NeZero n], 0 < k → 1 < n →
    ∀ P ∈ normalizedPairs k (CyclicTime n), ∀ Q : CyclicPair n,
      CyclicMove k P Q → Q ∈ normalizedPairs k (CyclicTime n) := by
  rintro k n _ hk hn ⟨A, B⟩ ⟨⟨hA, hB, lag⟩, s, t⟩ Q move
  have left := cyclic_lags k n hk hn A hA
  have right := cyclic_lags k n hk hn B hB
  rcases move with ⟨u, v, rfl⟩ | ⟨σ, rfl⟩ | ⟨m, hm, rfl⟩ | rfl | rfl | rfl
  · refine ⟨⟨fun _ => hA _, fun _ => hB _, ?_⟩,
      (Equiv.sum_comp (Equiv.mulRight u) A).trans s, (Equiv.sum_comp (Equiv.mulRight v) B).trans t⟩
    intro x hx
    exact (congrArg₂ (· + ·) ((left x).2.1 u) ((right x).2.1 v)).trans (lag x hx)
  · refine ⟨⟨fun _ => hA _, fun _ => hB _, ?_⟩,
      (σ.toEquiv.sum_comp A).trans s, (σ.toEquiv.sum_comp B).trans t⟩
    intro x hx
    have ne : σ x ≠ 1 := fun eq => hx (σ.injective (eq.trans σ.map_one.symm))
    exact (congrArg₂ (· + ·) ((left x).2.2 σ) ((right x).2.2 σ)).trans (lag (σ x) ne)
  · exact ⟨⟨fun i => letter_pow (hA i), fun i => letter_pow (hB i),
      power_lag hk hm hA hB lag⟩, power_sum hk hm hA s, power_sum hk hm hB t⟩
  · exact ⟨⟨hB, hA, swap_lags lag⟩, t, s⟩
  · exact ⟨⟨adjoint_row hA, hB, fun x hx =>
      (congrArg (· + autocorrelation B x) (left x).1).trans (lag x hx)⟩, adjoint_sum s, t⟩
  · exact ⟨⟨hA, adjoint_row hB, fun x hx =>
      (congrArg (autocorrelation A x + ·) (right x).1).trans (lag x hx)⟩, s, adjoint_sum t⟩

end ConductorDescent
