module

public import ConductorDescent.Interval.Small.Trim
import ConductorDescent.SmallNorm.IndexedBlocks
import ConductorDescent.Interval.AssemblyBags

/-!
# Two different cycles must carry the two corrections
-/

public section

namespace ConductorDescent.Interval.Small

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ}

variable {S T U V : Finset G} {t : G}

theorem keep_cost (hk : k ≠ 0) (h : Packing k X L) (f : G → ℂ)
    (hit : ∀ x ∈ S, f x ∈ X) (inj : ∀ q : ℕ, q.Prime → Set.InjOn (fun x => f x ^ q) ↑S)
    (miss : ∀ x ∈ S, ∀ q ∈ L, (f x) ^ q ≠ 1) : S.card + X.count 1 ≤ L.length := by
  induction h generalizing S with
  | nil =>
    have empty : S = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by simpa using hit x hx
    simp [empty]
  | @cons q a X L qp _ ha _ ih =>
    let P := fun x => f x ∈ cycleBag q a
    have small : (S.filter P).card ≤ 1 := by
      apply card_le_one.mpr
      intro x l y r
      obtain ⟨hx, u⟩ := mem_filter.mp l
      obtain ⟨hy, v⟩ := mem_filter.mp r
      exact inj q qp hx hy ((cycle_power qp u).trans (cycle_power qp v).symm)
    have combined : (S.filter P).card + (cycleBag q a).count 1 ≤ 1 := by
      by_cases mem : 1 ∈ cycleBag q a
      · have empty : S.filter P = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨sx, u⟩ := mem_filter.mp hx
          exact miss x sx q (by simp) ((cycle_power qp u).trans
            ((cycle_power qp mem).symm.trans (one_pow _)))
        rw [empty, card_empty, zero_add]
        exact Multiset.nodup_iff_count_le_one.mp
          (full_block qp (letter_ne_zero hk ha)).1 _
      rwa [Multiset.count_eq_zero.mpr mem, add_zero]
    have rest := ih (S := S.filter (fun x => ¬ P x))
      (fun x h => (Multiset.mem_add.mp (hit x (mem_filter.mp h).1)).resolve_left
        (mem_filter.mp h).2)
      (fun r rp => (inj r rp).mono (filter_subset _ _))
      (fun x hx r hr => miss x (mem_filter.mp hx).1 r (List.mem_cons_of_mem _ hr))
    rw [Multiset.count_add, List.length_cons, ← card_filter_add_card_filter_not (s := S) P]
    omega

variable [Group G]

theorem cross_inj (hk : k ≠ 0) (row : IsRow k A) (qp : q.Prime) (rp : r.Prime) (diff : q ≠ r)
    (left : Block A q S) (right : Block A r T) (t : G) (m : ℕ) (mp : m.Prime) :
    Set.InjOn (fun x => (A x * star (A (x * t))) ^ m) ↑(S.filter fun x => x * t ∈ T) := by
  intro x hx y hy eq
  obtain ⟨sx, tx⟩ := mem_filter.mp hx
  obtain ⟨sy, ty⟩ := mem_filter.mp hy
  dsimp only at eq
  rw [star_eq_inv hk (row _), star_eq_inv hk (row _), ← div_eq_mul_inv,
    ← div_eq_mul_inv] at eq
  have nz (x) := letter_ne_zero hk (row x)
  exact (power_ratio (nz _) (nz _) (nz _) qp rp diff mp (left.2 x sx y sy)
    (right.2 _ tx _ ty) eq).elim (left.1 sx sy)
    (fun e => mul_right_cancel (right.1 tx ty e))

theorem fewer_cuts [Fintype G] (hk : k ≠ 0) (row : IsRow k A)
    (qp : q.Prime) (rp : r.Prime) (ne : q ≠ r)
    (left : Block A q S) (right : Block A r T) (h : Packing k (rowBag (correctedList A B t)) L)
    (miss : ∀ x ∈ S, x * t ∈ T → ∀ m ∈ L, (A x / A (x * t)) ^ m ≠ 1) :
    cuts S T t + 2 ≤ L.length := by
  have le := keep_cost (S := S.filter fun x => x * t ∈ T) hk h
    (fun x => A x * star (A (x * t)))
    (fun x _ => Multiset.mem_map.mpr ⟨.inl (some x), mem_univ_val _, rfl⟩)
    (cross_inj hk row qp rp ne left right t)
    (fun x hx m hm => by
      rw [star_eq_inv hk (row _), ← div_eq_mul_inv]
      exact miss x (mem_filter.mp hx).1 (mem_filter.mp hx).2 m hm)
  rw [Assembly.corrected, Multiset.count_add] at le
  have two : ({1, 1} : Multiset ℂ).count 1 = 2 := by simp
  rw [two] at le
  unfold cuts
  omega

omit [Group G] in
theorem small_block (left : Block A q S) (sub : U ⊆ S) : Block A q U :=
  ⟨left.1.mono sub, fun _ hx _ hy => left.2 _ (sub hx) _ (sub hy)⟩

end ConductorDescent.Interval.Small
