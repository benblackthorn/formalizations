module

public import ConductorDescent.Census24.OddLabels

/-!
# Counting the sites of a single label

Each completed pentagon contributes five entries. In the lag
equations every nonzero label difference collects a multiple
of five physical edges.
-/

public section

namespace ConductorDescent.Census24.OddLabels

open Pentagon Finset

variable {q : ℕ}

/-- Physical sites carrying the given label. -/
@[expose]
def sites (u : Word q) (x : ZMod q) := univ.filter fun i => label q (u i) = x

theorem mem_sites {u : Word q} {i : ZMod 24} {x : ZMod q} :
    i ∈ sites u x ↔ label q (u i) = x := by simp [sites]

variable [NeZero q] {u v : Word q}

private theorem total (hq : q.Coprime 5) (u : Word q) (x : ZMod q) :
    (∑ d : ZMod 5, fixed u ((ZMod.chineseRemainder hq.symm).symm (d,x))) =
      (sites u x).card + mark x := by
  let e := ZMod.chineseRemainder hq.symm
  have item (a : Digit q) :
      (∑ d : ZMod 5, if a = e.symm (d,x) then 1 else 0 : ℕ) =
        if label q a = x then 1 else 0 := by
    have he (d : ZMod 5) :
        a = e.symm (d,x) ↔ reduce q a = d ∧ label q a = x := by
      rw [RingEquiv.eq_symm_apply, show e a = _ from read_digit hq a, Prod.mk.injEq]
    simp only [he]
    by_cases h : label q a = x <;> simp [h]
  have hm : (∑ d : ZMod 5, mark (e.symm (d,x))) = mark x := by
    simpa only [mark, eq_comm (a := (0 : Digit q)), eq_comm (a := x), map_zero]
      using item 0
  simp only [fixed, sum_add_distrib, number]
  rw [sum_comm, hm, sites, card_filter]
  exact congrArg (· + mark x) (sum_congr rfl fun i _ => item _)

private theorem same_label (hq : q.Coprime 5) (x : ZMod q) (d : ZMod 5) :
    5*(ZMod.chineseRemainder hq.symm).symm (d,x) = 5*(↑x.val : Digit q) := by
  rw [label_eq, map_natCast, ZMod.natCast_zmod_val]
  exact congrArg Prod.snd ((read_digit hq _).symm.trans
    ((ZMod.chineseRemainder hq.symm).apply_symm_apply (d,x)))

theorem count_sites (hq : q.Coprime 5) (h : Complete u) (x : ZMod q) :
    (sites u x).card + mark x = 5 * (number u x.val + mark x) := by
  have hm : mark (↑x.val : Digit q) = mark x := by
    have hx := ZMod.val_lt x
    simp only [mark, ← ZMod.val_eq_zero, ZMod.val_natCast_of_lt (by omega : x.val < 5*q)]
  rw [← total hq u]
  have he (d : ZMod 5) :
      fixed u ((ZMod.chineseRemainder hq.symm).symm (d,x)) = number u x.val + mark x :=
    (h _ _ (same_label hq x d)).trans (congrArg (_ + ·) hm)
  rw [sum_congr rfl fun i _ => he i, sum_const, card_univ, ZMod.card, smul_eq_mul]

theorem edge_dvd (hq : q.Coprime 5) (h : Pooled u v) {t : ZMod 24} (ht : t ≠ 0)
    {x : ZMod q} (hx : x ≠ 0) :
    5 ∣ (sites (differences u t) x).card + (sites (differences v t) x).card := by
  have he (d : ZMod 5) := pooled_iff.mp h t ht _ _ (same_label hq x d)
  have hm := congrArg₂ (· + ·) (total hq (differences u t) x)
    (total hq (differences v t) x)
  rw [← sum_add_distrib, sum_congr rfl fun i _ => he i, sum_const, card_univ, ZMod.card,
    smul_eq_mul, show mark x = 0 from ite_eq_right hx, add_zero, add_zero] at hm
  exact dvd_of_mul_right_eq _ hm

end ConductorDescent.Census24.OddLabels
