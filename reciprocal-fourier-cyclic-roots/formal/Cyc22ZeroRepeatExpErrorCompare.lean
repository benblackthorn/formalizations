module

public import Cyc22ZeroRepeatExpErrorWeight

public section

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open Polynomial
open scoped BigOperators

private theorem sum_keep_left {I A B : Type} [Fintype I] [DecidableEq I]
    [Fintype A] [Fintype B] (f : (I → A ⊕ B) → F) (g : (I → A) → F)
    (same : ∀ k, f (Sum.inl ∘ k) = g k)
    (vanish : ∀ k j e, k j = Sum.inr e → f k = 0) :
    (∑ k, f k) = ∑ k, g k := by
  classical
  let lift : (I → A) ↪ (I → A ⊕ B) :=
    ⟨fun k => Sum.inl ∘ k, fun _ _ h => funext fun i => Sum.inl.inj (congrFun h i)⟩
  calc
    _ = ∑ k ∈ Finset.univ.map lift, f k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ out
      by_cases h : ∀ j, ∃ a : A, Sum.inl a = k j
      · choose l hl using h
        exact (out (Finset.mem_map.mpr ⟨l,Finset.mem_univ _,funext hl⟩)).elim
      · obtain ⟨j,hj⟩ := not_forall.mp h
        cases he : k j with
        | inl a => exact (hj ⟨a,he.symm⟩).elim
        | inr e => exact vanish k j e he
    _ = _ := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun k _ => same k

private theorem low_det_coeff {I A B : Type} [Fintype I] [DecidableEq I]
    [Fintype A] [Fintype B] (d : ℕ)
    (R : Matrix I A F[X]) (C : Matrix A I F[X])
    (U : Matrix I (A ⊕ B) F[X]) (V : Matrix (A ⊕ B) I F[X])
    (M N : Matrix I I F[X]) (hm : M = U * V) (hn : N = R * C)
    (same : ∀ k : I → A,
      (U.submatrix id (Sum.inl ∘ k)).det * ∏ j, V (Sum.inl (k j)) j =
        (R.submatrix id k).det * ∏ j, C (k j) j)
    (vanish : ∀ k : I → A ⊕ B, ∀ j e, k j = Sum.inr e → Function.Injective k →
      ((U.submatrix id k).det * ∏ i, V (k i) i).coeff d = 0) :
    M.det.coeff d = N.det.coeff d := by
  rw [hm,hn,rectangular_det_expand, rectangular_det_expand]
  simp only [finsetSum_coeff]
  refine sum_keep_left _ _ ?_ ?_
  · intro k
    exact congrArg (fun p : F[X] => p.coeff d) (same k)
  · intro k j e he
    by_cases hi : Function.Injective k
    · exact vanish k j e he hi
    · rw [det_duplicate_choice _ hi, zero_mul, coeff_zero]

/-- The physical ordered columns are never permuted: the finite-sum bijection
changes only the tag of an old exponent. A new error slot remains labelled by
the original column it belongs to. -/
theorem exp8_det_error_low (z L : Fin 5 → F) (E : Matrix (Fin 5) (Fin 5) F[X])
    {d : ℕ} (hd : d < 15) :
    ((exp8 z L + (X : F[X])^9 • E).det).coeff d = ((exp8 z L).det).coeff d := by
  exact low_det_coeff (I := Fin 5) (A := Fin 9) (B := Fin 5) d
    (rowPowers z) (columnPowers L) (extendedRows z E) (extendedColumns L) _ _
    (exp8_error_factor z L E) (exp8_factor z L) (extended_low_term z L E)
    (fun k j e he hi => extended_term_low_zero z L E k (extended_error_heavy hi j e he) hd)

end RF.CyclicRootRoles.At22.ZeroRepeat
