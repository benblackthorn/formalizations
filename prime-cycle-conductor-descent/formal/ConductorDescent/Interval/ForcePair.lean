module

public import ConductorDescent.Interval.ThirdTally

/-!
# A pigeonhole test for two missing differences

At any quotient lag a source and two disjoint targets
which avoid both differences must fit inside one nine-point
fibre. The same argument applies at the other end.
-/

public section

namespace ConductorDescent.Interval.Force

universe u v

open Boundary Finset Digits Third
open scoped Classical

variable {G : Type u} [Group G] [Fintype G] {π : G →* Nine.Three} {t : G}
  {f : G → Fin 7} {d e : Fin 7}

/-- Sum two disjoint populations in each fibre. -/
@[expose]
def combine (x y : Nine.Triple) : Nine.Triple :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)

private theorem two (π : G →* Nine.Three) (f : G → Fin 7) (j : Fin 3) (ne : d ≠ e) :
    Nine.table π (sites f d ∪ sites f e) j =
      combine (Nine.table π (sites f d) j) (Nine.table π (sites f e) j) := by
  have dis : Disjoint (sites f d) (sites f e) := disjoint_left.mpr fun x h k =>
    ne ((mem_filter.mp h).2.symm.trans (mem_filter.mp k).2)
  have card (U : Finset G) (y : Nine.Three) :
      population π U y = (U.filter fun x => π x = y).card := by unfold population; congr 2
  have parts (y : Nine.Three) : population π (sites f d ∪ sites f e) y =
      population π (sites f d) y + population π (sites f e) y := by
    rw [card, card, card, filter_union, card_union_of_disjoint]
    exact dis.mono (filter_subset _ _) (filter_subset _ _)
  simp only [Nine.table, parts, combine]

private theorem avoid (h : column f t d = 0) (x : G) : f x - f (x*t) ≠ d := by
  intro eq
  have le := single_le_sum (f := fun y => if f y - f (y*t) = d then 1 else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ x)
  rw [ite_eq_left eq, ← column, h] at le
  contradiction

theorem source (n : Fintype.card G = 27) (onto : Function.Surjective π)
    (pos : π t = Multiplicative.ofAdd 1) (ne : d ≠ e)
    (hd : column f t d = 0) (he : column f t e = 0) (i : Fin 7) :
    (Nine.column (Nine.table π (sites f i) 0)
      (combine (Nine.table π (sites f (i-d)) 1) (Nine.table π (sites f (i-e)) 1))).2.2 ≤ 9 := by
  have h := Nine.read_excess n onto (sites f i) (sites f (i-d) ∪ sites f (i-e)) 1 t pos
  have zero : cuts (sites f i) (sites f (i-d) ∪ sites f (i-e)) t = 0 := by
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
    intro x hx
    obtain ⟨l,r⟩ := mem_filter.mp hx
    have eq := (mem_filter.mp l).2
    rcases mem_union.mp r with a | b
    · exact avoid hd x (by rw [eq, (mem_filter.mp a).2, sub_sub_cancel])
    exact avoid he x (by rw [eq, (mem_filter.mp b).2, sub_sub_cancel])
  rw [Nine.read, two _ _ _ (sub_right_injective.ne ne), zero, add_zero] at h
  exact h

theorem target (n : Fintype.card G = 27) (onto : Function.Surjective π)
    (pos : π t = Multiplicative.ofAdd 1) (ne : d ≠ e)
    (hd : column f t d = 0) (he : column f t e = 0) (i : Fin 7) :
    (Nine.column (combine (Nine.table π (sites f (i+d)) 0) (Nine.table π (sites f (i+e)) 0))
      (Nine.table π (sites f i) 1)).2.2 ≤ 9 := by
  have h := Nine.read_excess n onto (sites f (i+d) ∪ sites f (i+e)) (sites f i) 1 t pos
  have zero : cuts (sites f (i+d) ∪ sites f (i+e)) (sites f i) t = 0 := by
    refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
    intro x hx
    obtain ⟨l,r⟩ := mem_filter.mp hx
    have eq := (mem_filter.mp r).2
    rcases mem_union.mp l with a | b
    · exact avoid hd x (by rw [eq, (mem_filter.mp a).2, add_sub_cancel_left])
    exact avoid he x (by rw [eq, (mem_filter.mp b).2, add_sub_cancel_left])
  rw [Nine.read, two _ _ _ (fun h => ne (add_left_cancel h)), zero, add_zero] at h
  exact h

end ConductorDescent.Interval.Force
