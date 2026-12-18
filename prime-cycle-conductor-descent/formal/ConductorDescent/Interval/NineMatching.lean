module

import ConductorDescent.Interval.NineDensity
public import ConductorDescent.Interval.NineSupport

/-!
# The necessary tests on every column

If every native count is a multiple of seven, the mass of
each projected bin is divisible by seven, and the minimum
support of either summand is bounded by its quotient.
An excess forcing fourteen at all nine lags would exceed
the entire mass of the two rectangles.
-/

public section

namespace ConductorDescent.Interval.Nine

universe u v

open Boundary Finset
open scoped Classical

variable {G : Type u} [Group G] [Fintype G] {π : G →* Three}
    {S T U V : Finset G}

private theorem light (n : Fintype.card G = 27) (onto : Function.Surjective π)
    {w : G → ℕ} (dv : ∀ t, 7 ∣ w t) (total : ∑ t, w t = 98) (h : Fin 3) :
    ∃ t, π t = Multiplicative.ofAdd h ∧ w t ≤ 7 := by
  by_contra! bad
  let E := univ.filter fun t => π t = Multiplicative.ofAdd h
  have card : E.card = 9 := size n onto _
  have sum : E.card * 14 ≤ ∑ t ∈ E, w t := by
    rw [← smul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro t ht
    have high := bad t (mem_filter.mp ht).2
    have := dv t
    omega
  have upper := (sum_le_sum_of_subset (f := w) (subset_univ E)).trans_eq total
  omega

theorem check_column (n : Fintype.card G = 27) (onto : Function.Surjective π)
    (dv : ∀ t, 7 ∣ cuts S T t + cuts U V t)
    (total : (∑ t, (cuts S T t + cuts U V t)) = 98) (h : Fin 3) :
    compatible (read π S T h) (read π U V h) := by
  let w := fun t => cuts S T t + cuts U V t
  have mass : (∑ t with π t = Multiplicative.ofAdd h, w t) =
      (read π S T h).1 + (read π U V h).1 := by
    unfold w
    rw [sum_add_distrib, read_mass, read_mass]
  have mult : 7 ∣ (read π S T h).1 + (read π U V h).1 :=
    mass ▸ dvd_sum (fun t _ => dv t)
  have l := (read_support n π (fun t => Nat.le_add_right (cuts S T t) _) dv h).trans_eq mass
  have r := (read_support n π (fun t => Nat.le_add_left (cuts U V t) _) dv h).trans_eq mass
  obtain ⟨t, ht, low⟩ := light n onto dv total h
  have := read_excess n onto S T h t ht
  have := read_excess n onto U V h t ht
  simp only [compatible, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨Nat.mod_eq_zero_of_dvd mult, l⟩, r⟩, by omega⟩

private theorem legal {x y : Profile} (possible : possible x y)
    (mass : x.1.1 + x.2.1.1 + x.2.2.1 = 49)
    (other : y.1.1 + y.2.1.1 + y.2.2.1 = 49) :
    admissible x ∧ admissible y := by
  simp only [Nine.possible, compatible, Bool.and_eq_true, decide_eq_true_eq] at possible
  simp only [admissible, decide_eq_true_eq]
  omega

theorem check_pair (n : Fintype.card G = 27) (onto : Function.Surjective π)
    (s : S.card = 7) (t : T.card = 7) (u : U.card = 7) (v : V.card = 7)
    (dv : ∀ x, 7 ∣ cuts S T x + cuts U V x) :
    ∃ a ∈ candidates, ∃ b ∈ candidates, possible a b := by
  have total : (∑ x, (cuts S T x + cuts U V x)) = 98 := by
    rw [sum_add_distrib, cuts_sum, cuts_sum, s, t, u, v]
  let a := profile (table π S 0) (table π T 0)
  let b := profile (table π U 0) (table π V 0)
  have ok : possible a b := by
    unfold a b
    rw [read_profile, read_profile, possible]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
      ⟨check_column n onto dv total 0, check_column n onto dv total 1⟩,
      check_column n onto dv total 2⟩
  have test := legal ok (by
    unfold a
    rw [read_profile]
    exact (read_total π S T).trans (by rw [s, t])) (by
    unfold b
    rw [read_profile]
    exact (read_total π U V).trans (by rw [u, v]))
  exact ⟨a, candidate (table_mem π s) (table_mem π t) test.1,
    b, candidate (table_mem π u) (table_mem π v) test.2, ok⟩

end ConductorDescent.Interval.Nine
