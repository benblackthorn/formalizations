module

public import PolynomialSums
import PSEvalProofs
import PSNonempty
import PSFurtherResults

/-! Directional bias and strong program bounds for cubics on `6 * t` bits. -/

public section
noncomputable section
open Classical
namespace PolynomialSums.Examples

private theorem direction_scale {C : ℕ} (hC : 0 < C) :
    ∃ t : ℕ, 6 ≤ t ∧ C * (6 * t) ≤ t ^ 2 ∧ C * 3 ≤ t ∧ C * (6 * t) ≤ t ^ 3 := by
  let t := 6 * C
  have ht : 6 ≤ t := by unfold t; omega
  have hn : C * (6 * t) = t ^ 2 := by rw [← Nat.mul_assoc, Nat.mul_comm C 6, sq]
  exact ⟨t, ht, hn.le, by unfold t; omega,
    hn.le.trans (Nat.pow_le_pow_right (by omega) (by decide))⟩

/-- The probability that the directional estimate at bias one eighth fails is at most
`2^(-6t)`. -/
theorem direction_tail_applied :
    ∃ t : ℕ, 6 ≤ t ∧ Rare (fun f : Coeff (6 * t) 3 => ¬ GoodDirections t 3 f) (6 * t) := by
  obtain ⟨C, hC, tail⟩ := direction_tail 2 le_rfl
  obtain ⟨t, ht, hn, hb, hq⟩ := direction_scale hC
  exact ⟨t, ht, tail (6 * t) t 3 (6 * t) (by omega) (by omega) hn hb hq⟩

/-- Some cubic satisfies the directional estimate and passes the parallel test
after addition of the constant polynomial one. For constant sections signed by
one index bit, fewer than `2^(t + 2)` rows have absolute score above one half. -/
theorem direction_test_applied :
    ∃ t : ℕ, 6 ≤ t ∧ ∃ (f : Coeff (6 * t) 3) (p : Coeff (6 * t) 2),
      GoodDirections t 3 f ∧ (∀ x, eval p x = 1) ∧
      SectionTest true t (t + 2) 1 (fun x => eval f x + eval p x) ∧
      ∃ (T : (V (5 * t) × V t) ≃ₗ[F] V (6 * t)) (j : Fin t),
        let g := fun i : V t => AffineMap.const F (V (5 * t)) i
        let σ := fun i : V t => i j
        UniformRows g ∧ ParallelRows g ∧ σ ≠ 0 ∧
        Nat.card {x : V (5 * t) // 1 / (2 : ℝ) <
          |sectionScore (fun z => eval f z + eval p z) T g σ x|} < 2 ^ (t + 2) := by
  obtain ⟨C, hC, tail⟩ := direction_tail 2 le_rfl
  obtain ⟨t, ht, hn, hb, hq⟩ := direction_scale hC
  have rare := tail (6 * t) t 3 (6 * t) (by omega) (by omega) hn hb hq
  obtain ⟨f, hf⟩ := exists_good_of_rare rare (by omega)
  have good := not_not.mp hf
  obtain ⟨p, hp⟩ := exists_eval_prod_affine (a := 6 * t) (D := 2)
    (∅ : Finset Unit) (fun _ => 0) (by simp)
  simp only [Finset.prod_empty] at hp
  have dims : 5 * t + t = 6 * t := by omega
  let T : (V (5 * t) × V t) ≃ₗ[F] V (6 * t) := by
    rw [← dims]
    exact LinearEquiv.symm
      { toEquiv := (Fin.appendEquiv (5 * t) t).symm
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
  let j : Fin t := ⟨0, by omega⟩
  let g := fun i : V t => AffineMap.const F (V (5 * t)) i
  have uniform : UniformRows g := by
    intro x y
    change Nat.card {i : V t // i = y} * 2 ^ t = 2 ^ t
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_eq, one_mul]
  have parallel : ParallelRows g := fun _ _ => rfl
  refine ⟨t, ht, f, p, good, hp, direction_test 2 (6 * t) t 1 (by omega) (by omega) f good p,
    T, j, uniform, parallel, ?_, ?_⟩
  · exact fun h => one_ne_zero (show (1 : F) = 0 from congrFun h (fun _ => 1))
  · simpa only [pow_one] using direction_test 2 (6 * t) t 1 (by omega) (by omega) f good p
      (5 * t) t dims T g (fun i => i j) uniform (fun _ => parallel)

/-- Except with probability at most `2^(-6t)`, the strong program bound with bias term
one eighth holds for every perturbation of degree at most two. -/
theorem strong_correlation_applied :
    ∃ t : ℕ, 6 ≤ t ∧ Rare (fun f : Coeff (6 * t) 3 => ∃ p : Coeff (6 * t) 2,
      ¬ ProgramBound true t (t + 6) 3 (fun x => eval f x + eval p x)) (6 * t) := by
  obtain ⟨C, hC, bound⟩ := strong_correlation 2 le_rfl
  obtain ⟨t, ht, hn, hb, hq⟩ := direction_scale hC
  exact ⟨t, ht, bound (6 * t) t 3 (6 * t) (by omega) (by omega) hn hb hq⟩

end PolynomialSums.Examples
