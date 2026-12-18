module

public import ConductorDescent.Applications.NativeRows
import Mathlib.Algebra.Group.Equiv.Basic

/-!
# A symmetry preserving every transition count

Time reversal together with digit negation takes each edge to
the edge in reverse order. Its digit increase is unchanged.
-/

public section

namespace ConductorDescent.Nineteen

/-- Simultaneous negation of time and digit. -/
@[expose]
def reverse (u : Word) : Word := fun i => -u (-i)

/-- Choose whether to apply the simultaneous negation. -/
@[expose]
def reflect (u : Word) (b : Bool) : Word := if b then reverse u else u

theorem reverse_reverse (u : Word) : reverse (reverse u) = u := by
  funext i
  simp [reverse]

theorem Flat.reflect {u : Word} (h : Flat u) (b : Bool) : Flat (reflect u b) := by
  cases b
  · exact h
  intro d
  have hd := h (-d)
  rw [sites, Finset.card_filter, ← Equiv.sum_comp (Equiv.neg (ZMod 19))] at hd
  rw [sites, Finset.card_filter]
  change (∑ i : ZMod 19, if u (-i) = -d then 1 else 0 : ℕ) + _ = 4 at hd
  simp only [neg_eq_zero] at hd
  change (∑ i : ZMod 19, if -u (-i) = d then 1 else 0 : ℕ) + _ = 4
  simp only [neg_eq_iff_eq_neg]
  exact hd

theorem reflect_centre {u : Word} (h : centre u 0 = 0) (b : Bool) :
    centre (reflect u b) 0 = 0 := by
  cases b
  · exact h
  rw [centre, sites, Finset.sum_filter, ← Equiv.sum_comp (Equiv.neg (ZMod 19))] at h
  change (∑ i : ZMod 19, if u (-i) = 0 then -i else 0) = 0 at h
  rw [centre, sites, Finset.sum_filter]
  simpa only [reflect, ite_true, reverse, neg_eq_zero, neg_neg, ← Finset.sum_neg_distrib, neg_ite,
    neg_zero] using congrArg Neg.neg h

theorem hist_reflect (u : Word) (b : Bool) (t : ZMod 19) (d : ZMod 5) :
    hist (reflect u b) t d = hist u t d := by
  cases b
  · rfl
  let e := (Equiv.neg (ZMod 19)).trans (Equiv.subRight t)
  rw [hist, hist, ← e.sum_comp (fun i => if u (i+t) - u i = d then (1 : ℕ) else 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if -u (-(i+t)) - -u (-i) = d then 1 else 0 : ℕ) =
    if u (-i-t+t) - u (-i-t) = d then 1 else 0
  rw [sub_add_cancel, neg_sub_neg, neg_add, sub_eq_add_neg (-i)]

end ConductorDescent.Nineteen
