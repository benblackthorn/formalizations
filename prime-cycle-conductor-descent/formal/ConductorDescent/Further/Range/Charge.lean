module

public import ConductorDescent.Further.Range.Capacity
import ConductorDescent.Interval.Realization
import ConductorDescent.Interval.ListCycles

/-!
# The total charge of a directed rectangle

For each lag, reserve a cycle for each correction and for each extra
occurrence of one. At most one other charged crossing fits in any
remaining cycle. Sum over the nonidentity lags.
-/

public section

namespace ConductorDescent.Further.Range

open Boundary ConductorDescent.Interval Interval.Time Finset
open scoped Classical

universe u

variable {k p q r : ℕ} {G : Type u} {A B : G → ℂ} {S T : Finset G}

variable [Group G] [Fintype G]

/-- Uncorrected products equal to one in the companion row. -/
@[expose]
noncomputable def repeats (B : G → ℂ) (t : G) : ℕ :=
  (univ.filter fun x => B x * star (B (x * t)) = 1).card

private theorem two_more (A B : G → ℂ) (t : G) (S : Finset G) :
    (repeats B t + 2) + (S.filter fun x => A x * star (A (x * t)) = 1).card ≤
      (rowBag (correctedList A B t)).count 1 := by
  have sub := card_le_card (filter_subset_filter
    (fun x => A x * star (A (x * t)) = 1) (subset_univ S))
  rw [repeats, count_rowBag, occurrences, card_filter, card_filter, card_filter,
    Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option]
  simp only [correctedList, completedRow, Sum.elim_inl, Sum.elim_inr,
    Option.elim_none, Option.elim_some, ↓reduceIte]
  rw [card_filter, card_filter] at sub
  exact (show ∀ a b c : ℕ, a ≤ b → c + 2 + a ≤ 1 + b + (1 + c) by omega) _ _ _ sub

/-- All the charged crossings in one direction at right lag t. -/
@[expose]
noncomputable def chargedSites (A : G → ℂ) (S T : Finset G) (t : G) : Finset G :=
  S.filter fun x => x * t ∈ T ∧ Charged (A x / A (x * t))

theorem charged_at_lag {L : List ℕ} (ko : Odd k)
    (qp : q.Prime) (rp : r.Prime) (diff : q ≠ r) (row : IsRow k A)
    (left : Block A q S) (right : Block A r T) (t : G)
    (cyc : Packing k (rowBag (correctedList A B t)) L) :
    (chargedSites A S T t).card + (repeats B t + 2) ≤ L.length := by
  let f := fun x => A x * star (A (x * t))
  have ratio (x) : f x = A x / A (x * t) := by
    rw [div_eq_mul_inv, ← star_eq_inv ko.pos.ne' (row (x * t))]
  refine reserved_limit cyc ko f ?_ ?_
    (two_more A B t _) ?_
  · intro x _
    exact Multiset.mem_map.mpr ⟨.inl (some x), mem_univ_val _, rfl⟩
  · intro x hx
    rw [ratio]
    exact (mem_filter.mp hx).2.2
  · intro m mp x hx y hy h
    obtain ⟨sx, tx, _⟩ := mem_filter.mp hx
    obtain ⟨sy, ty, _⟩ := mem_filter.mp hy
    dsimp only at h
    rw [ratio, ratio] at h
    have nz (x) := letter_ne_zero ko.pos.ne' (row x)
    exact (power_ratio (nz _) (nz _) (nz _) qp rp diff mp (left.2 x sx y sy)
      (right.2 _ tx _ ty) h).elim (left.1 sx sy) (fun e => mul_right_cancel (right.1 tx ty e))

/-- A directed crossing uses one lag, and none occurs at the identity. -/
theorem charged_with_repeats {j : ℕ} (ko : Odd k)
    (qp : q.Prime) (rp : r.Prime) (diff : q ≠ r) (row : IsRow k A)
    (left : Block A q S) (right : Block A r T) (dis : Disjoint S T)
    (cyc : ∀ t : G, t ≠ 1 →
      ∃ L, Packing k (rowBag (correctedList A B t)) L ∧ L.length ≤ j) :
    ((S ×ˢ T).filter fun z => Charged (A z.1 / A z.2)).card +
      (∑ t ∈ univ.erase 1, repeats B t) ≤ (j - 2) * (Fintype.card G - 1) := by
  let c := fun t => (chargedSites A S T t).card
  have count : (∑ t, c t) = ((S ×ˢ T).filter fun z => Charged (A z.1 / A z.2)).card := by
    simp only [c, chargedSites, card_filter, sum_product]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    have h := Equiv.sum_comp (Equiv.mulLeft x)
      (fun y => if y ∈ T ∧ Charged (A x / A y) then (1 : ℕ) else 0)
    refine h.trans ?_
    simp only [← card_filter]
    congr 1
    ext y
    simp
  have zero : c 1 = 0 := by
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
    intro x hx
    exact disjoint_left.mp dis (mem_filter.mp hx).1 (by simpa using (mem_filter.mp hx).2.1)
  rw [← count, ← sum_erase_add _ c (mem_univ 1), zero, add_zero, mul_comm,
    ← card_univ, ← card_erase_of_mem (mem_univ (1 : G)), ← smul_eq_mul, ← sum_const,
    ← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  obtain ⟨L, pack, hi⟩ := cyc t (mem_erase.mp ht).1
  have cap := charged_at_lag ko qp rp diff row left right t pack
  dsimp [c]
  omega

theorem charged_total (ko : Odd k) (least : p = k.minFac)
    (qp : q.Prime) (rp : r.Prime) (diff : q ≠ r) (row : IsRow k A)
    (left : Block A q S) (right : Block A r T) (dis : Disjoint S T)
    (cyc : ∀ t : G, t ≠ 1 → Cycles k (rowBag (correctedList A B t))) :
    ((S ×ˢ T).filter fun z => Charged (A z.1 / A z.2)).card ≤
      (2 * ((Fintype.card G + 1) / p) - 2) * (Fintype.card G - 1) := by
  refine le_trans le_self_add (charged_with_repeats (B := B) ko qp rp diff row left right dis ?_)
  intro t ne
  obtain ⟨L, pack⟩ := lengths (cyc t ne)
  exact ⟨L, pack, pack.limit ko least (corrected_length A B t)⟩

end ConductorDescent.Further.Range
