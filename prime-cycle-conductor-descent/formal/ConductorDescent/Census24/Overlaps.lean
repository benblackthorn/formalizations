module

import ConductorDescent.Census24.Convolution
public import ConductorDescent.Census24.Refinement

/-!
# Lag counts after compression

For each digit difference, sum the multiplicity products at lag s.
This counts ordered pairs with that digit difference and time lag s
modulo the compression length. Pooling the two words fixes the sum.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

namespace Windows

/-- A multiplicity table indexed by time residue and digit. -/
abbrev Counts := ℕ → ℕ → ℕ

/-- The two remaining binary refinements. -/
@[expose]
def Late (r : ℕ) : Prop := r = 6 ∨ r = 12

/-- Five terms in one inner product with cyclic shift d. -/
@[expose]
def innerFive (a b : ℕ → ℕ) (d : ℕ) : ℕ :=
  ∑ k ∈ range 5, a k * b ((k+5-d)%5)

/-- Count the ordered site pairs at time lag s and digit difference d. -/
@[expose]
def overlap (m : ℕ) (c : Counts) (s d : ℕ) : ℕ :=
  ∑ j ∈ range m, innerFive (c j) (c ((j+s)%m)) d

/-- The actual multiplicities of a word. -/
@[expose]
def actual (m : ℕ) (w : Word) : Counts := fun j d => bin m w j d

/-- The pooled count at length 2r, including the corrected zero lag. -/
@[expose]
def needed (r s d : ℕ) : ℕ :=
  if d == 0 then 8*(12/r) + (if s == 0 then 40 else 0)
  else 10*(12/r - (if s == 0 then 1 else 0))

variable {r m j s d : ℕ}

theorem Late.step (hr : Late r) : Step r := Or.inr hr

private theorem digit_sub (a : ℕ) (hd : d < 5) :
    (↑((a+5-d)%5) : ZMod 5) = ↑a - ↑d := by
  rw [ZMod.natCast_mod, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]

private theorem innerFive_eq (w : Word) (m j k : ℕ) (hd : d < 5) :
    innerFive (actual m w j) (actual m w k) d =
      ∑ x : ZMod 24, if x.val%m = j then bin m w k (w x - d) else 0 := by
  rw [← sum_bin w m j (fun t => bin m w k (t-d)), innerFive,
    ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun a _ => ?_
  let x : ZMod 5 := a
  change bin m w j ↑x.val * bin m w k ↑((x.val+5-d)%5) =
    bin m w j x * bin m w k (x-d)
  rw [digit_sub x.val hd, ZMod.natCast_zmod_val]

private theorem lag (x t : ZMod 24) (hm : m ∣ 24) (hs : s < m) :
    (x+t).val%m = (x.val%m+s)%m ↔ t.val%m = s := by
  rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hm, Nat.mod_add_mod]
  exact ⟨fun h => Nat.mod_eq_of_modEq (Nat.ModEq.add_left_cancel' x.val h) hs,
    fun h => Nat.ModEq.add_left x.val (h.trans (Nat.mod_eq_of_lt hs).symm)⟩

private theorem grouped (w : Word) (hm : m ∣ 24) (hs : s < m) (hd : d < 5) :
    overlap m (actual m w) s d =
      ∑ t : ZMod 24, if t.val%m = s then count (difference w t) d else 0 := by
  simp only [overlap, innerFive_eq _ _ _ _ hd]
  rw [sum_comm]
  have split_sum (t : ZMod 24) :
      (if t.val%m = s then count (difference w t) d else 0) =
      ∑ x, if t.val%m = s then (if difference w t x = d then 1 else 0) else 0 := by
    by_cases h : t.val%m = s <;>
      simp only [h, ite_true, ite_false, count, card_filter, sum_const_zero]
  simp only [sum_ite_eq, mem_range, Nat.mod_lt _ (by omega : 0 < m), ite_true, split_sum]
  rw [sum_comm (s := univ) (t := univ)]
  refine sum_congr rfl fun x _ => ?_
  rw [bin, card_filter]
  rw [← Equiv.sum_comp (Equiv.addLeft x)
    (fun y => if y.val%m = (x.val%m+s)%m ∧ w y = w x - d then 1 else 0 : ZMod 24 → ℕ)]
  simp only [Equiv.coe_addLeft, lag _ _ hm hs, difference,
    show ∀ y : ZMod 5, y = w x - d ↔ w x - y = d by
      intro y; rw [eq_sub_iff_add_eq, sub_eq_iff_eq_add', eq_comm], ite_and]
  rfl

private theorem needed_eq (hr : Late r) (hs : s < 2*r) (hd : d < 5) :
    (∑ t : ZMod 24, if t.val%(2*r) = s then demand t d else 0) = needed r s d := by
  have he : ∀ x : Fin (2*r), ∀ y : Fin 5,
      (∑ t : ZMod 24, if t.val%(2*r) = x.val then demand t y.val else 0) =
        needed r x.val y.val := by
    rcases hr with rfl | rfl <;> decide +kernel
  exact he ⟨s,hs⟩ ⟨d,hd⟩

theorem overlap_pool (hr : Late r) {P : Words} (hp : Valid P)
    (hs : s < 2*r) (hd : d < 5) :
    overlap (2*r) (actual (2*r) P.1) s d + overlap (2*r) (actual (2*r) P.2) s d =
      needed r s d := by
  rw [grouped _ hr.step.double hs hd, grouped _ hr.step.double hs hd,
    ← sum_add_distrib, ← needed_eq hr hs hd]
  exact sum_congr rfl fun t _ => by split <;> simp [pooled hp]

end Windows

end ConductorDescent.Census24
