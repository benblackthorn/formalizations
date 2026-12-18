module

public import ConductorDescent.Interval.RowBlocks
import ConductorDescent.Interval.ListCycles

/-!
# Bounding the products between two blocks of unequal prime lengths

At a fixed lag, distinct crossings from the first block to the
second remain distinct after any common prime power. Thus a single
prime cycle in the corrected lag contains at most one of them.
-/

public section

namespace ConductorDescent.Interval

open Boundary

open Finset
open scoped Classical

universe u

variable {k p q r : ℕ} {G : Type u} {A B : G → ℂ} {S T : Finset G}

/-- Equal prime powers of two crossings force one of their endpoints to agree. -/
theorem power_ratio {a b c d : ℂ} (nb : b ≠ 0)
    (nc : c ≠ 0) (nd : d ≠ 0)
    (qp : q.Prime) (rp : r.Prime) (diff : q ≠ r) (pp : p.Prime)
    (l : a ^ q = b ^ q) (s : c ^ r = d ^ r)
    (eq : (a / c) ^ p = (b / d) ^ p) : a = b ∨ c = d := by
  have u : (a / b) ^ q = 1 := by rw [div_pow, l, div_self (pow_ne_zero _ nb)]
  have v : (c / d) ^ r = 1 := by rw [div_pow, s, div_self (pow_ne_zero _ nd)]
  have h : (a / b) ^ p = (c / d) ^ p := by
    rw [div_pow, div_pow, div_eq_div_iff (pow_ne_zero _ nb) (pow_ne_zero _ nd)]
    rw [div_pow, div_pow, div_eq_div_iff (pow_ne_zero _ nc) (pow_ne_zero _ nd)] at eq
    exact eq.trans (mul_comm _ _)
  have cop := (Nat.coprime_primes qp rp).mpr diff
  have one : (a / b) ^ p = 1 := orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes cop
      (orderOf_dvd_of_pow_eq_one (by rw [pow_right_comm, u, one_pow]))
      (orderOf_dvd_of_pow_eq_one (by rw [h, pow_right_comm, v, one_pow])))
  by_cases pq : p = q
  · subst p
    exact .inr ((div_eq_one_iff_eq nd).mp (orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes cop (orderOf_dvd_of_pow_eq_one (h.symm.trans one))
        (orderOf_dvd_of_pow_eq_one v))))
  exact .inl ((div_eq_one_iff_eq nb).mp (orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes ((Nat.coprime_primes pp qp).mpr pq)
      (orderOf_dvd_of_pow_eq_one one) (orderOf_dvd_of_pow_eq_one u))))

theorem one_per_cycle {X : Multiset ℂ} (cyc : Cycles k X)
    (least : p = k.minFac) (f : G → ℂ) (hit : ∀ x ∈ S, f x ∈ X)
    (inj : ∀ q : ℕ, q.Prime → Set.InjOn (fun x => f x ^ q) ↑S) :
    p * S.card ≤ X.card := by
  induction cyc generalizing S with
  | nil =>
    have empty : S = ∅ := eq_empty_iff_forall_notMem.mpr fun x h => by simpa using hit x h
    simp [empty]
  | @cons q a qp dv _ Y _ ih =>
    let P := fun x => f x ∈ cycleBag q a
    have small : (S.filter P).card ≤ 1 := by
      apply card_le_one.mpr
      intro x l y r
      obtain ⟨hx, u⟩ := mem_filter.mp l
      obtain ⟨hy, v⟩ := mem_filter.mp r
      exact inj q qp hx hy ((cycle_power qp u).trans (cycle_power qp v).symm)
    have next : p * (S.filter (fun x => ¬ P x)).card ≤ Y.card := by
      apply ih
      · intro x h
        have h' := mem_filter.mp h
        exact (Multiset.mem_add.mp (hit x h'.1)).resolve_left h'.2
      · exact fun r rp => (inj r rp).mono (filter_subset _ _)
    have low : p ≤ q := least ▸ Nat.minFac_le_of_dvd qp.two_le dv
    have enough : p * (S.filter P).card ≤ q := by simpa using Nat.mul_le_mul low small
    rw [Multiset.card_add, card_cycleBag, ← card_filter_add_card_filter_not (s := S) P, mul_add]
    exact Nat.add_le_add enough next

variable [Group G] [Fintype G]

/-- Count the directed edges of right lag t from S to T. -/
@[expose]
noncomputable def cuts (S T : Finset G) (t : G) : ℕ :=
  (S.filter fun x => x * t ∈ T).card

theorem block_limit (hk : k ≠ 0) (least : p = k.minFac)
    (qp : q.Prime) (rp : r.Prime) (diff : q ≠ r) (row : IsRow k A)
    (left : Block A q S) (right : Block A r T) (t : G)
    (cyc : Cycles k (rowBag (correctedList A B t))) :
    p * cuts S T t ≤ 2 * (Fintype.card G + 1) := by
  rw [← corrected_length A B t]
  let f := fun x => A x * star (A (x * t))
  apply one_per_cycle cyc least f
  · intro x _
    exact Multiset.mem_map.mpr ⟨.inl (some x), mem_univ_val _, rfl⟩
  · intro m mp x hx y hy h
    obtain ⟨sx, tx⟩ := mem_filter.mp hx
    obtain ⟨sy, ty⟩ := mem_filter.mp hy
    dsimp only [f] at h
    rw [star_eq_inv hk (row _), star_eq_inv hk (row _), ← div_eq_mul_inv, ← div_eq_mul_inv] at h
    have nz (x) := letter_ne_zero hk (row x)
    exact (power_ratio (nz _) (nz _) (nz _) qp rp diff mp (left.2 x sx y sy)
      (right.2 _ tx _ ty) h).elim (left.1 sx sy) (fun e => mul_right_cancel (right.1 tx ty e))

theorem cuts_sum (S T : Finset G) : ∑ t, cuts S T t = S.card * T.card := by
  rw [← smul_eq_mul, ← sum_const]
  simp only [cuts, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have h := Equiv.sum_comp (Equiv.mulLeft x) (fun y => if y ∈ T then (1 : ℕ) else 0)
  exact h.trans (by simp)

end ConductorDescent.Interval
