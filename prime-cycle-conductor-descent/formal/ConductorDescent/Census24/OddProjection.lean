module

public import ConductorDescent.Census24.OddSlots

/-!
# Reading the two coordinates of an exponent

The completion mark contributes only at projected digit zero
and label zero. Every projected digit has the same completed
label inventory.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

variable {q : ℕ}

/-- An exponent with prescribed projected digit and slot label. -/
@[expose]
def pairDigit (hq : q.Coprime 5) (d : ZMod 5) (x : ZMod q) : Digit q :=
  (ZMod.chineseRemainder hq.symm).symm (d,x)

variable [NeZero q] {u : Word q} {xs : Slots q}

theorem pairDigit_eq (hq : q.Coprime 5) {a : Digit q} {d : ZMod 5} {x : ZMod q} :
    a = pairDigit hq d x ↔ reduce q a = d ∧ label q a = x := by
  rw [pairDigit, RingEquiv.eq_symm_apply, read_digit hq, Prod.mk.injEq]

theorem pairDigit_label (hq : q.Coprime 5) (d : ZMod 5) (x : ZMod q) :
    label q (pairDigit hq d x) = x :=
  (pairDigit_eq hq |>.mp rfl).2

theorem inventory_at (hq : q.Coprime 5) (hu : Complete u) (h : Listed u xs)
    (d : ZMod 5) (x : ZMod q) :
    fixed u (pairDigit hq d x) = (0::xs).count x := by
  rw [fixed, hu (pairDigit hq d x) (x.val : Digit q) (label_eq.mpr (by
    rw [pairDigit_label, map_natCast, ZMod.natCast_zmod_val]))]
  have hm : mark (↑x.val : Digit q) = mark x := by
    have hx := ZMod.val_lt x
    simp only [mark, ← ZMod.val_eq_zero, ZMod.val_natCast_of_lt (by omega : x.val < 5*q)]
  rw [hm, ← h.count]
  simp only [List.count_cons, beq_iff_eq, mark, eq_comm (a := x)]

theorem mark_present (hq : q.Coprime 5) (hu : Complete u)
    {d : ZMod 5} (hd : d ≠ 0) : ∃ i, reduce q (u i) = d ∧ label q (u i) = 0 := by
  obtain ⟨xs,hx⟩ := listed hu
  have hh := inventory_at hq hu hx d 0
  have hn : pairDigit hq d 0 ≠ 0 := by
    intro he
    exact hd ((pairDigit_eq hq |>.mp he.symm).1.symm.trans (map_zero _))
  have hm : 0 < (0::xs).count 0 := List.count_pos_iff.mpr (List.mem_cons_self ..)
  rw [← hh, fixed, show mark (pairDigit hq d 0) = 0 from ite_eq_right hn, add_zero,
    number, ← card_filter, card_pos] at hm
  obtain ⟨i,hi⟩ := hm
  exact ⟨i,(pairDigit_eq hq).mp (mem_filter.mp hi).2⟩

theorem projected_sum {M : Type} [AddCommMonoid M] (hq : q.Coprime 5)
    (u : Word q) (f : ZMod q → M) (d : ZMod 5) :
    (∑ i, if reduce q (u i) = d then f (label q (u i)) else 0) +
      (if d = 0 then f 0 else 0) =
    ∑ x, fixed u (pairDigit hq d x) • f x := by
  have item (a : Digit q) :
      (∑ x, (if a = pairDigit hq d x then 1 else 0 : ℕ) • f x) =
        if reduce q a = d then f (label q a) else 0 := by
    by_cases hd : reduce q a = d <;> simp [pairDigit_eq hq, hd, ite_smul]
  have hm : (∑ x, mark (pairDigit hq d x) • f x) =
      if d = 0 then f 0 else 0 := by
    simpa only [mark, eq_comm (a := (0 : Digit q)), eq_comm (a := d), map_zero] using item 0
  simp only [fixed, add_smul, sum_add_distrib, hm, number, sum_smul]
  rw [sum_comm]
  simp only [item]

end ConductorDescent.Census24.OddLabels
