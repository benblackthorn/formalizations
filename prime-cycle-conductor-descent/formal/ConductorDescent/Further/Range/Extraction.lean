module

public import ConductorDescent.Further.Range.Charge
public import ConductorDescent.Further.Range.Axes

/-!
# From submultisets to sites

Two specified parts of a row bag occupy disjoint sets of positions,
even if the parts share some letters. This lets the same capacity
argument handle full blocks and the one punctured block.
-/

public section

namespace ConductorDescent.Further.Range

open Boundary ConductorDescent.Interval Finset
open scoped Classical

universe u

variable {k p q r : ℕ} {G : Type u} {A B : G → ℂ} {S T : Finset G}

variable {X Y : Multiset ℂ} {a b : ℂ}

theorem realize_part (A : G → ℂ) (h : X ≤ S.val.map A) :
    ∃ U : Finset G, U ⊆ S ∧ U.val.map A = X := by
  induction X using Multiset.induction_on generalizing S with
  | empty => exact ⟨∅, empty_subset _, by simp⟩
  | @cons a R ih =>
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le h
      (Multiset.mem_cons_self _ _))
    have cut : S.val = x ::ₘ (S.erase x).val := by
      rw [erase_val, Multiset.cons_erase hx]
    rw [cut, Multiset.map_cons, Multiset.cons_le_cons_iff] at h
    obtain ⟨U, sub, eq⟩ := ih h
    have out : x ∉ U := fun mem => (mem_erase.mp (sub mem)).1 rfl
    refine ⟨insert x U, insert_subset_iff.mpr ⟨hx, sub.trans (erase_subset _ _)⟩, ?_⟩
    rw [insert_val_of_notMem out, Multiset.map_cons, eq]

theorem realize_two [Fintype G] (A : G → ℂ) (h : X + Y ≤ rowBag A) :
    ∃ S T : Finset G, Disjoint S T ∧ S.val.map A = X ∧ T.val.map A = Y := by
  obtain ⟨S, _, eq⟩ := realize_part (S := univ) A (le_self_add.trans h)
  have whole : S.disjUnion (univ \ S) sdiff_disjoint.symm = univ := by
    ext x
    simp
  have split : rowBag A = X + (univ \ S).val.map A := by
    unfold rowBag
    conv_lhs => rw [← whole, disjUnion_val, Multiset.map_add, eq]
  rw [split, add_le_add_iff_left] at h
  obtain ⟨T, sub, val⟩ := realize_part A h
  exact ⟨S, T, sdiff_disjoint.symm.mono_right sub, eq, val⟩

theorem block_part (qp : q.Prime) (nz : a ≠ 0) (h : S.val.map A ≤ cycleBag q a) :
    Block A q S := by
  have nd : (cycleBag q a).Nodup :=
    Multiset.Nodup.map (cycle_entry_injective qp nz) Finset.univ.nodup
  have inj := (Multiset.nodup_map_iff_inj_on S.nodup).mp (Multiset.nodup_of_le h nd)
  have power (x) (hx : x ∈ S) : A x ^ q = a ^ q :=
    cycle_power qp (Multiset.mem_of_le h (Multiset.mem_map.mpr ⟨x, hx, rfl⟩))
  exact ⟨fun x hx y hy e => inj x hx y hy e,
    fun x hx y hy => (power x hx).trans (power y hy).symm⟩

variable [Group G] [Fintype G]

/-- The strict form counts a repeated letter even when its ratio is one. -/
theorem crossing_limit (ko : Odd k) (least : p = k.minFac) (row : IsRow k A)
    (cyc : ∀ t : G, t ≠ 1 → Cycles k (rowBag (correctedList A B t)))
    (qp : q.Prime) (rp : r.Prime) (diff : q ≠ r) (ha : a ∈ roots k) (hb : b ∈ roots k)
    (sub : X + Y ≤ rowBag A) (l : X ≤ cycleBag q a) (rgt : Y ≤ cycleBag r b)
    (sx : 2 ≤ X.card) (sy : 2 ≤ Y.card) :
    (X.card - 1) * (Y.card - 1) <
      (2 * ((Fintype.card G + 1) / p) - 2) * (Fintype.card G - 1) := by
  obtain ⟨S, T, dis, rfl, rfl⟩ := realize_two A sub
  simp only [Multiset.card_map, card_val] at sx sy ⊢
  have left := block_part qp (letter_ne_zero ko.pos.ne' ha) l
  have right := block_part rp (letter_ne_zero ko.pos.ne' hb) rgt
  exact (charge_strict qp rp diff (fun x => letter_ne_zero ko.pos.ne' (row x))
    left right sx sy).trans_le (charged_total ko least qp rp diff row left right dis cyc)


end ConductorDescent.Further.Range
