module

public import ConductorDescent.Interval.Upper.TwoCounts

/-!
# A class of at least fourteen sites and eighteen low-agreement shifts
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

open Finset
open scoped Classical

variable {z : ℂ}
  {w : Triple k A} {v : Triple k B}

theorem frequent (hk : 0 < k) (n : Fintype.card G = 34) (first : w.TwoPrimes)
    (a : IsRow 143 A) (mixed : ¬ (w.q = w.r ∧ w.r = w.s)) :
    ∃ d : ℂ, 14 ≤ powerCount 13 d (rowBag A) := by
  have neg : w.e = 1 := by
    have := mt (Triple.uniform_34 first n).mp mixed
    have := w.mark
    omega
  obtain ⟨l, r⟩ := Triple.at_34 first n
  obtain ⟨d, eq⟩ := Multiset.card_eq_one.mp ((w.codes_size 13).trans (r.trans neg))
  have base := w.all_tags first a
  have known : d ^ 11 = 1 := by
    have mem := (w.code_mem (q := 13) (z := d)).mp
      (by rw [eq]; exact Multiset.mem_singleton_self _)
    obtain ⟨i, _, rfl⟩ := mem_image.mp mem
    rw [← pow_mul]
    exact base i
  have high := Triple.population hk (by decide : Nat.Prime 13) (fun i => (first i).symm)
    (by decide) rfl base known
  rw [eq, Multiset.count_singleton_self] at high
  have adj := w.adjust 13 d
  rw [neg] at adj
  exact ⟨d, by split_ifs at adj <;> omega⟩

variable [Group G]

theorem eighteen_shifts (b : Bounds k 11 G) (pair : (A, B) ∈ legendrePairs k G)
    (n : Fintype.card G = 34) (first : w.TwoPrimes) (last : v.TwoPrimes)
    (a : IsRow 143 A) (c : IsRow 143 B) (h : Counts k 2 A B) :
    ∃ T : Finset G, 18 ≤ T.card ∧ ∀ t ∈ T, powerCount 13 1 (products t A) ≤ 2 := by
  let f (t : G) := powerCount 13 1 (rowBag (correctedList A B t))
  let U := univ.erase (1 : G)
  have size : U.card = 33 := by rw [show U = univ.erase (1 : G) from rfl,
    card_erase_of_mem (mem_univ _), card_univ, n]
  let T := U.filter fun t => f t = 4
  have sum (t : G) (ht : t ∈ U) : f t + 26 * (if f t = 4 then 1 else 0) = 30 := by
    have hi : f t = 4 ∨ f t = 30 := two_counts b.odd.pos a c h t (mem_erase.mp ht).1
    split <;> omega
  have total := sum_congr rfl sum
  rw [sum_add_distrib, ← mul_sum, ← card_filter, sum_const, size, smul_eq_mul] at total
  change (∑ t ∈ U, f t) + 26 * T.card = 33 * 30 at total
  have lim : ∑ t ∈ U, f t ≤ 524 := agreement_budget b pair n first last
  refine ⟨T, by omega, ?_⟩
  intro t ht
  have eq := (mem_filter.mp ht).2
  unfold f at eq
  rw [corrected_count] at eq
  omega

end ConductorDescent.Interval.Upper
