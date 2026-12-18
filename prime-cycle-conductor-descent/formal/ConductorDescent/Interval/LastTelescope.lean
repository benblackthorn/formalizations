module

public import ConductorDescent.Interval.LastSevenths
import ConductorDescent.Interval.AssemblyBags
import ConductorDescent.Interval.PowerImages

/-!
# Telescoping on the group

Multiplying over a whole lag cancels every occurrence with
its translate. If removing full sevens leaves q copies of
one multiset of seventh roots and q is prime to seven,
that multiset has product one.
-/

public section

namespace ConductorDescent.Interval.Last

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
variable {X Y : Multiset ℂ} {q i : ℕ}

private theorem telescope (row : IsRow 1001 A) (t : G) : (products t A).prod = 1 := by
  have den : (∏ x, A (x * t)) = ∏ x, A x := Equiv.prod_comp (Equiv.mulRight t) A
  have nz : (∏ x, A x) ≠ 0 := prod_ne_zero_iff.mpr (fun x _ =>
    letter_ne_zero (by decide) (row x))
  change (∏ x, A x * star (A (x * t))) = 1
  simp only [star_eq_inv (by decide : 1001 ≠ 0) (row _), ← div_eq_mul_inv,
    prod_div_distrib, den, div_self nz]

theorem telescope_corrected (l : IsRow 1001 A) (d : IsRow 1001 B) (t : G) :
    (rowBag (correctedList A B t)).prod = 1 := by
  rw [Assembly.corrected, Multiset.prod_add, Multiset.prod_add, telescope l, telescope d]
  simp

private theorem pow_prod (X : Multiset ℂ) (q : ℕ) : (X.map (· ^ q)).prod = X.prod ^ q := by
  simpa using (Multiset.prod_map_pow (f := id) (m := X) (n := q))

theorem batch_prod (cop : Nat.Coprime 7 q) (tel : X.prod = 1) (letters : AllLetters 7 Y)
    (eq : X.map (· ^ 143) = i • seven + q • Y) : Y.prod = 1 := by
  apply coprime_roots cop
  · rw [← pow_prod]
    apply Multiset.prod_eq_one
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
    exact letters x hx
  have h := congrArg Multiset.prod eq
  rw [pow_prod, tel, one_pow, Multiset.prod_add, Multiset.prod_nsmul, seven_prod, one_pow,
    one_mul, Multiset.prod_nsmul] at h
  exact h.symm

theorem pair_ones (size : Y.card = 2) (tel : Y.prod = 1) : Y.count 1 = 0 ∨ Y.count 1 = 2 := by
  obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.mp size
  by_cases a : x = 1
  · subst x
    simp at tel
    simp [tel]
  by_cases b : y = 1
  · simp [b, a] at tel
  exact .inl (Multiset.count_eq_zero.mpr (by simp [Ne.symm a, Ne.symm b]))

end ConductorDescent.Interval.Last
