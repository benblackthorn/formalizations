module

public import ConductorDescent.Further.AtFortyFour.Fibres.BlockIdentity

/-!
# One occupied fibre of each colour

Reversing the two base indices in a pair of ordinary equations
forces equal squared moduli. The exceptional lag has an extra nonzero
term that is absent from the equation with interchanged indices.
-/

public section

namespace ConductorDescent.FortyFour

open Finset

/-- Subtract fibre indices in the cyclic or Klein group according to `k`. -/
def minusFour (k : Bool) (s d : I) : I := if k then s-d else s ^^^ d

private theorem reverse (k : Bool) (s d c : I) :
    plus k c d = s ↔ c = minusFour k s d := by
  revert k s d c
  decide +kernel

private theorem choices (k : Bool) (r s : I) (h : r ≠ s) :
    (∃ d e, plus k r d = minusFour k s e ∧ minusFour k s d = plus k r e ∧
      plus k s d ≠ r ∧ plus k s e ≠ r) ∧
    (∃ d e, plus k r d = minusFour k s e ∧ minusFour k s d = plus k r e ∧
      plus k s d = r ∧ plus k s e ≠ r) := by
  revert k r s
  decide +kernel

private theorem cancel (k : Bool) (r s : I) (T : I → ℂ)
    {P M : ℂ} (h : r ≠ s) (hp : P ≠ 0) (hm : M ≠ 0) (ht : ∀ c, T c ≠ 0)
    (eq : ∀ d, P * star (T (plus k r d)) + T (minusFour k s d) * star M +
      (if plus k s d = r then M * star P else 0) = 0) : False := by
  obtain ⟨⟨d,e,u,v,a,b⟩,⟨f,g,w,x,y,z⟩⟩ := choices k r s h
  have eq₁ := eq d
  have eq₂ := congrArg star (eq e)
  rw [ite_eq_right a, add_zero, u, v] at eq₁
  rw [ite_eq_right b, add_zero, star_add, star_mul, star_mul, star_star,
    star_star, star_zero] at eq₂
  have same : P * star P - M * star M = 0 := by
    apply mul_right_cancel₀ (star_ne_zero.mpr (ht (minusFour k s e)))
    rw [zero_mul]
    linear_combination star P * eq₁ - star M * eq₂
  have eq₃ := eq f
  have eq₄ := congrArg star (eq g)
  rw [ite_eq_left y, w, x] at eq₃
  rw [ite_eq_right z, add_zero, star_add, star_mul, star_mul, star_star,
    star_star, star_zero] at eq₄
  apply mul_ne_zero (mul_ne_zero hm (star_ne_zero.mpr hp)) (star_ne_zero.mpr hp)
  linear_combination star P * eq₃ - star M * eq₄ - star (T (minusFour k s g)) * same

variable {G : Type*} [Fintype G] [CommGroup G] {k : Bool} {n : ℕ}

private theorem three_blocks (H : Higher 3 n G) (f : Chart k G) (d : I) :
    let T (c) := block H f c (0 : ZMod 3)
    let P (c) := block H f c (1 : ZMod 3)
    let M (c) := block H f c (2 : ZMod 3)
    (∑ c, P c * star (T (plus k c d))) + (∑ c, T c * star (M (plus k c d))) +
      (∑ c, M c * star (P (plus k c d))) = 0 := by
  have all : (univ : Finset (ZMod 3)) = {0,1,2} := by decide
  have eq := block_identity H f (1 : ZMod 3) (dvd_pow_self 3 (Nat.succ_ne_zero n))
    ((active_iff _).mpr (by decide)) d
  rw [sum_comm, all, sum_insert (by decide), sum_insert (by decide), sum_singleton,
    show (0 : ZMod 3) - 1 = 2 by decide, sub_self, show (2 : ZMod 3) - 1 = 1 by decide,
    add_left_comm, ← add_assoc] at eq
  exact eq

theorem single_impossible (H : Higher 3 n G) (f : Chart k G) (r s : I) (h : r ≠ s)
    (base : ∀ c, ∃ i, (code H f c i : ZMod 3) = 0)
    (one : ∀ c, (∃ i, (code H f c i : ZMod 3) = 1) ↔ c = r)
    (two : ∀ c, (∃ i, (code H f c i : ZMod 3) = 2) ↔ c = s) : False := by
  let T (c) := block H f c (0 : ZMod 3)
  let P (c) := block H f c (1 : ZMod 3)
  let M (c) := block H f c (2 : ZMod 3)
  have t (c) : T c ≠ 0 := block_ne (base c).choose_spec
  have p : P r ≠ 0 := block_ne ((one r).mpr rfl).choose_spec
  have m : M s ≠ 0 := block_ne ((two s).mpr rfl).choose_spec
  refine cancel k r s T h p m t fun d => ?_
  have pp (c) : P c = if c = r then P r else 0 := by
    split
    · subst c; rfl
    next e => exact block_vanish fun i hi => e ((one c).mp ⟨i,hi⟩)
  have mm (c) : M c = if c = s then M s else 0 := by
    split
    · subst c; rfl
    next e => exact block_vanish fun i hi => e ((two c).mp ⟨i,hi⟩)
  have eq := three_blocks H f d
  change (∑ c, P c * star (T (plus k c d))) + (∑ c, T c * star (M (plus k c d))) +
    (∑ c, M c * star (P (plus k c d))) = 0 at eq
  conv at eq =>
    lhs
    lhs
    rhs
    arg 2
    ext c
    rw [mm]
    simp only [reverse]
  conv at eq =>
    lhs
    lhs
    lhs
    arg 2
    ext c
    rw [pp]
  conv at eq =>
    lhs
    rhs
    arg 2
    ext c
    rw [mm]
  simp only [ite_mul, zero_mul, apply_ite star, star_zero, mul_ite, mul_zero,
    sum_ite_eq', mem_univ, ite_true] at eq
  rwa [pp (plus k s d), apply_ite star, star_zero, mul_ite, mul_zero] at eq

end ConductorDescent.FortyFour
