module

public import ConductorDescent.Interval.TimePacking
public import ConductorDescent.Interval.BlockCrossings

/-!
# Crossings counted against a prescribed packing
-/

public section

namespace ConductorDescent.Interval.Time

universe u v

open Boundary Finset
open scoped Classical

variable {k q r : ℕ} {G : Type u} {X : Multiset ℂ} {L : List ℕ} {S T : Finset G}

private theorem Packing.one (h : Packing k X L) (f : G → ℂ)
    (hit : ∀ x ∈ S, f x ∈ X) (inj : ∀ q : ℕ, q.Prime → Set.InjOn (fun x => f x ^ q) ↑S) :
    S.card ≤ L.length := by
  induction h generalizing S with
  | nil =>
    have empty : S = ∅ := eq_empty_iff_forall_notMem.mpr fun x h => by simpa using hit x h
    simp [empty]
  | @cons q a _ _ qp _ _ _ ih =>
    let P := fun x => f x ∈ cycleBag q a
    have small : (S.filter P).card ≤ 1 := by
      apply card_le_one.mpr
      intro x l y r
      obtain ⟨hx, u⟩ := mem_filter.mp l
      obtain ⟨hy, v⟩ := mem_filter.mp r
      exact inj q qp hx hy ((cycle_power qp u).trans (cycle_power qp v).symm)
    have rem := ih (S := S.filter (fun x => ¬ P x))
      (fun x h => (Multiset.mem_add.mp (hit x (mem_filter.mp h).1)).resolve_left
        (mem_filter.mp h).2)
      (fun r rp => (inj r rp).mono (filter_subset _ _))
    rw [← card_filter_add_card_filter_not (s := S) P, List.length_cons]
    omega

variable [Group G] [Fintype G] {A B : G → ℂ}

theorem Packing.cross {t : G} (h : Packing k (rowBag (correctedList A B t)) L)
    (hk : k ≠ 0) (row : IsRow k A) (qp : q.Prime) (rp : r.Prime) (diff : q ≠ r)
    (left : Block A q S) (right : Block A r T) :
    cuts S T t ≤ L.length := by
  let f := fun x => A x * star (A (x * t))
  apply h.one f
  · intro x _
    exact Multiset.mem_map.mpr ⟨.inl (some x), mem_univ_val _, rfl⟩
  · intro m mp x hx y hy hxy
    obtain ⟨sx, tx⟩ := mem_filter.mp hx
    obtain ⟨sy, ty⟩ := mem_filter.mp hy
    dsimp only [f] at hxy
    rw [star_eq_inv hk (row _), star_eq_inv hk (row _), ← div_eq_mul_inv,
      ← div_eq_mul_inv] at hxy
    have nz (x) := letter_ne_zero hk (row x)
    exact (power_ratio (nz _) (nz _) (nz _) qp rp diff mp (left.2 x sx y sy)
      (right.2 _ tx _ ty) hxy).elim (left.1 sx sy)
      (fun e => mul_right_cancel (right.1 tx ty e))

theorem capacity (dis : Disjoint S T) {b : ℕ} (bound : ∀ t : G, t ≠ 1 → cuts S T t ≤ b) :
    S.card * T.card ≤ (Fintype.card G - 1) * b := by
  have zero : cuts S T 1 = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨u, v⟩ := mem_filter.mp hx
    rw [mul_one] at v
    exact disjoint_left.mp dis u v
  rw [← cuts_sum, ← add_sum_erase _ _ (mem_univ 1), zero, zero_add]
  have le := sum_le_sum (s := univ.erase (1 : G))
    (fun t ht => bound t (mem_erase.mp ht).1)
  simpa only [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ _), card_univ] using le

end ConductorDescent.Interval.Time
