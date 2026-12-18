module

public import ConductorDescent.Census24.PositiveArrangement

/-!
# Slot loads

The ordered list has twelve entries. It records the multiplicity
of every digit in each child and the total number of selections.
-/

public section

namespace ConductorDescent.Pentagon.Positive

open Finset

theorem arrange_load {ds : List ℕ} {d : ℕ} (hn : ds.Nodup) (hd : d ∈ ds)
    (f g : ℕ → ℕ) (b : Bool) :
    (arrange ds f g).countP (fun p => p.1 == d && p.2 == b) =
      if b then f d else g d := by
  have he : d ∈ ds.toFinset := List.mem_toFinset.mpr hd
  cases b <;> simp only [arrange, List.countP_flatMap, Function.comp_def, List.countP_append,
    List.countP_replicate, Bool.false_beq, Bool.true_beq, Bool.not_true, Bool.not_false,
    Bool.and_true, Bool.and_false, Bool.false_eq_true, beq_iff_eq, ite_false,
    Nat.add_zero, Nat.zero_add, ite_true, ← List.sum_toFinset _ hn, sum_ite_eq', he]

theorem ordered_sum (x j n : ℕ) {F : Frame 5 4} (h : Sized F) :
    ((order x j).map fun d : ℕ => F n d).sum = 6 := by
  rw [((order_perm x j).map _).sum_eq, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  have he := h n
  rw [Grid.cyclic_sum] at he
  exact he

theorem letters_length {x : ℕ} (h : Parity.Good (Parity.read x)) {j : ℕ} (hj : j < 2) :
    (letters x j).length = 12 := by
  simp only [letters, List.length_flatMap, List.length_replicate]
  rw [((order_perm x j).map _).sum_eq, ← List.sum_toFinset _ List.nodup_range,
    List.toFinset_range]
  have he := h.1 j
  rw [Grid.cyclic_sum] at he
  refine Eq.trans ?_ he
  exact sum_congr rfl fun i hi => (Parity.field x hj (mem_range.mp hi)).symm

theorem getD_range {α : Type} {l : List α} {n : ℕ} (h : l.length = n) (z : α) :
    (List.range n).map (fun i => l.getD i z) = l := by
  refine List.ext_getElem (by simp [h]) ?_
  intro i h₁ h₂
  simp only [List.getElem_map, List.getElem_range, List.getD, List.getElem?_eq_getElem h₂]
  rfl

theorem arrange_at {ds : List ℕ} {f g : ℕ → ℕ} (hf : (ds.map f).sum = 6)
    (hg : (ds.map g).sum = 6) : (arrange ds f g).length = 12 := by
  simp only [arrange, List.length_flatMap, List.length_append, List.length_replicate,
    List.sum_map_add, hf, hg]

end ConductorDescent.Pentagon.Positive
