module

public import Cyc22PrimeField
public import RFC2pNewtonBlocks
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max

public section

namespace Legendre.Kary.Signed.C22PrimeNewton

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton

noncomputable section

attribute [local instance] primeFact

/-- Zero polynomial or polynomial with degree strictly below the bound. -/
abbrev BelowDegree (p : Polynomial F) (n : ℕ) : Prop := p = 0 ∨ p.natDegree < n

/-- The smaller degree allows zero, even for an empty block. -/
@[expose] def interp {n : ℕ} (y : Fin n → F) : Polynomial F :=
  ∑ i, Polynomial.C (y i / (Nat.factorial i.val : F)) * descPochhammer F i.val

theorem interp_degree {n : ℕ} (y : Fin n → F) : BelowDegree (interp y) n := by
  by_cases hz : n = 0
  · subst n
    left
    simp [interp]
  right
  have h : (interp y).natDegree ≤ n-1 := by
    unfold interp
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
    intro i _
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [descPochhammer_natDegree]
    omega
  omega

theorem factorial_unit {k : ℕ} (h : k < 11) : (Nat.factorial k : F) ≠ 0 :=
  (show ∀ i : Fin 11, (Nat.factorial i.val : F) ≠ 0 by decide) ⟨k,h⟩

theorem interp_value {n : ℕ} (hn : n ≤ 11) (y : Fin n → F) (m : ℕ) :
    (interp y).eval (m : F) = ∑ i, y i * (m.choose i.val : F) := by
  rw [interp,Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_mul,Polynomial.eval_C,descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,← mul_assoc,
    div_mul_cancel₀ _ (factorial_unit (i.isLt.trans_le hn))]

/-- The first nonzero coefficient is visible at its own node. -/
theorem interp_zero {n : ℕ} (hn : n ≤ 11) {y : Fin n → F} (hy : interp y = 0) : y = 0 := by
  classical
  suffices h : ∀ i, y i = 0 from funext h
  by_contra h
  obtain ⟨k,hk⟩ := not_forall.mp h
  let S := Finset.univ.filter fun i => y i ≠ 0
  have hs : S.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
  obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image S Fin.val hs
  have hz (j : Fin n) (_ : j ∈ Finset.univ) (hne : j ≠ i) :
      y j * (i.val.choose j.val : F) = 0 := by
    by_cases hj : y j = 0
    · rw [hj,zero_mul]
    have hle := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
    have hlt : i.val < j.val := lt_of_le_of_ne hle (fun e => hne (Fin.ext e.symm))
    rw [Nat.choose_eq_zero_of_lt hlt,Nat.cast_zero,mul_zero]
  have hu := interp_value hn y i.val
  rw [hy,Polynomial.eval_zero,Finset.sum_eq_single i hz
    (fun hn => (hn (Finset.mem_univ i)).elim),Nat.choose_self,Nat.cast_one,mul_one] at hu
  exact (Finset.mem_filter.mp hi).2 hu.symm

end

end Legendre.Kary.Signed.C22PrimeNewton
