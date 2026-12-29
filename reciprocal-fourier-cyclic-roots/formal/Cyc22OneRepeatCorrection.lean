module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

public section

open scoped BigOperators

namespace RF.CyclicRootRoles.At22.OneRepeatCorrection

open Polynomial

/-- The negative product needed by the integral inverse evaluator,
at the supplied primitive root itself. -/
theorem neg_product_eq_neg_eleven {w : ℂ} (hw : IsPrimitiveRoot w 11) :
    -(∏ k ∈ Finset.Icc (1 : ℕ) 10, (1 - w ^ k)) = (-11 : ℂ) := by
  classical
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have cop : ∀ i : Fin 11, i.val ≠ 0 → Nat.Coprime i.val 11 := by decide
  have keys : primitiveRoots 11 ℂ =
      (Finset.Icc (1 : ℕ) 10).image (fun k => w ^ k) := by
    ext z
    simp only [mem_primitiveRoots (by decide : 0 < 11), Finset.mem_image, Finset.mem_Icc]
    constructor
    · intro hz
      obtain ⟨k, hk, hpow⟩ := hw.eq_pow_of_pow_eq_one hz.pow_eq_one
      have hn : k ≠ 0 := by
        intro e
        subst k
        exact hz.ne_one (by decide) (by simpa only [pow_zero] using hpow.symm)
      exact ⟨k, ⟨Nat.pos_of_ne_zero hn, Nat.le_of_lt_succ hk⟩, hpow⟩
    · rintro ⟨k, ⟨lo, hi⟩, rfl⟩
      exact hw.pow_of_coprime k (cop ⟨k, Nat.lt_succ_of_le hi⟩ (Nat.ne_of_gt lo))
  have inj : Set.InjOn (fun k : ℕ => w ^ k) (↑(Finset.Icc (1 : ℕ) 10)) := by
    intro i hi j hj h
    exact hw.pow_inj (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
      (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2) h
  have eval11 : evalRingHom (1 : ℂ) (cyclotomic 11 ℂ) = 11 := by
    rw [cyclotomic_prime ℂ 11, map_sum]
    simp [coe_evalRingHom, eval_pow, eval_X]
  have e := congrArg (evalRingHom (1 : ℂ)) (cyclotomic_eq_prod_X_sub_primitiveRoots hw)
  rw [eval11, map_prod] at e
  simp only [map_sub, coe_evalRingHom, eval_X, eval_C] at e
  rw [keys, Finset.prod_image inj] at e
  exact congrArg Neg.neg e.symm

end RF.CyclicRootRoles.At22.OneRepeatCorrection
