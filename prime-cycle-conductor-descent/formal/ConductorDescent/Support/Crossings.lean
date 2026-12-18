module

public import ConductorDescent.Statements.CrossingRectangles
import ConductorDescent.Support.Base
import ConductorDescent.Support.Ratios
import ConductorDescent.Support.Edges
import ConductorDescent.Further.Range.Capacity

/-!
# Charging the composite entries of one directed rectangle
-/

public section

namespace ConductorDescent

open Boundary Finset
open scoped Classical

universe u

variable {k a b : ℕ} {G : Type u}

private theorem count_both (L : List CycleData) :
    (L.filter fun c => decide (1 ∈ cycleBag c.1 c.2)).length +
      (L.filter fun c => decide (1 ∉ cycleBag c.1 c.2)).length = L.length := by
  induction L with
  | nil => rfl
  | cons c L h =>
    by_cases hc : 1 ∈ cycleBag c.1 c.2 <;>
      simp only [List.filter_cons, hc, not_true_eq_false, not_false_eq_true,
        decide_true, decide_false,
        Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

theorem composite_uses_cycle {X : Multiset ℂ} {L : List CycleData} {S : Finset G}
    (hk : 1 < k) (ko : Odd k) (h : Decomposes k X L) (f : G → ℂ)
    (hit : ∀ x ∈ S, f x ∈ X) (cost : ∀ x ∈ S, compositeOrder (f x))
    (inj : ∀ q : ℕ, q.Prime → Set.InjOn (fun x => f x ^ q) ↑S) :
    S.card ≤ (L.filter fun c => decide (1 ∉ cycleBag c.1 c.2)).length := by
  have ch (x) (hx : x ∈ S) : Further.Range.Charged (f x) := by
    intro q qp he
    rcases (Nat.dvd_prime qp).mp (orderOf_dvd_of_pow_eq_one he) with e | e
    · exact orderOf_eq_one_iff.mp e
    · exact ((cost x hx).2 (e.symm ▸ qp)).elim
  have empty : (S.filter fun x => f x = 1) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    obtain ⟨xs, eq⟩ := mem_filter.mp hx
    exact (cost x xs).1.ne' (orderOf_eq_one_iff.mpr eq)
  have n := Further.Range.reserved_limit (e := X.count 1) h.packing ko f hit ch
    (by simp [empty]) inj
  rw [List.length_map, (base_cycles k hk ko X L h).1] at n
  have := count_both L
  omega

variable [Group G] {A : G → ℂ} {S T : Finset G}

private theorem across (pa : a.Prime) (pb : b.Prime) (ab : a ≠ b)
    (s : CycleBlock A a S) (t : CycleBlock A b T) (nz : ∀ x, A x ≠ 0) (r : G)
    (x : G) (hx : x ∈ directedEdge S T r) (y : G) (hy : y ∈ directedEdge S T r)
    (ne : x ≠ y) : orderOf (A x / A (x * r) / (A y / A (y * r))) = a * b := by
  obtain ⟨xs, xt⟩ := directed_mem.mp hx
  obtain ⟨ys, yt⟩ := directed_mem.mp hy
  exact diagonal_order pa pb ab (nz _) (nz _) (s.2.2 _ xs _ ys)
    (t.2.2 _ xt _ yt) (fun eq => ne (s.2.1 xs ys eq))
    (fun eq => ne (mul_right_cancel (t.2.1 xt yt eq)))

theorem crossing_cost :
  ∀ (G : Type u) [Group G] [Fintype G] [DecidableEq G], ∀ k a b : ℕ,
    1 < k → Odd k → a.Prime → b.Prime → a ≠ b → a ∣ k → b ∣ k →
    ∀ A B : G → ℂ, IsRow k A → IsRow k B →
    ∀ S T : Finset G, Disjoint S T → CycleBlock A a S → CycleBlock A b T →
      (∀ t : G, ∀ x ∈ directedEdge S T t, ∀ y ∈ directedEdge S T t, x ≠ y →
        orderOf ((A x / A (x * t)) / (A y / A (y * t))) = a * b) ∧
      ∀ L, LagLists k A B L →
        ((ratioList (S.image A) (T.image A)).filter compositeOrder).card ≤
          ∑ t ∈ Finset.univ.erase (1 : G),
            ((L t).filter fun c => decide (1 ∉ cycleBag c.1 c.2)).length := by
  intro G gr fint dec k a b hk ko pa pb ab _ _ A B ha _ S T dis s t
  have nz (x : G) := letter_ne_zero ko.pos.ne' (ha x)
  have main := across pa pb ab s t nz
  refine ⟨main, ?_⟩
  intro L h
  let w (x y : G) : ℕ := if compositeOrder (A x / A y) then 1 else 0
  rw [ratio_count, card_filter, sum_product, sum_image s.2.1]
  simp_rw [sum_image t.2.1]
  change (∑ x ∈ S, ∑ y ∈ T, w x y) ≤ _
  rw [← directed_sum dis w]
  apply sum_le_sum
  intro r hr
  let f (x : G) := A x / A (x * r)
  change (∑ x ∈ directedEdge S T r, if compositeOrder (f x) then 1 else 0) ≤ _
  rw [← card_filter]
  refine composite_uses_cycle hk ko (h r (mem_erase.mp hr).1) f ?_
    (fun _ hx => (mem_filter.mp hx).2) ?_
  · intro x _
    have e : A x * star (A (x * r)) = f x := by
      rw [star_eq_inv ko.pos.ne' (ha _)]
      rfl
    exact Multiset.mem_map.mpr ⟨.inl (some x), mem_univ_val _, e⟩
  intro q qp x hx y hy he
  by_contra ne
  have eq := main r x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 ne
  have dv : orderOf (f x / f y) ∣ q := by
    apply orderOf_dvd_of_pow_eq_one
    change f x ^ q = f y ^ q at he
    have ny : f y ≠ 0 := div_ne_zero (nz _) (nz _)
    rw [div_pow, he, div_self (pow_ne_zero q ny)]
  change orderOf (f x / f y) = a * b at eq
  rw [eq] at dv
  rcases (Nat.dvd_prime qp).mp dv with e | e
  · exact (one_lt_mul_of_lt_of_le pa.one_lt pb.one_lt.le).ne' e
  · exact Nat.not_prime_mul pa.ne_one pb.ne_one (e.symm ▸ qp)

theorem crossing_cost_statement : CrossingCost.{u} := crossing_cost

end ConductorDescent
