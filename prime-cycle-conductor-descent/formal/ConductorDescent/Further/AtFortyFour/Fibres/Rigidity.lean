module

public import ConductorDescent.Further.AtFortyFour.Masks.Trace

/-!
# Constancy on translates of the six-set

Each site other than the origin can be compared with the origin
by two overlapping triples. The other two terms cancel.
-/

public section

namespace ConductorDescent.FortyFour

open Finset

theorem read_test (x : Word) (a : J) :
    test x a = ∑ i, if i-a ∈ six then x i else 0 := by
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addLeft a)]
  simp only [Equiv.coe_addLeft, add_sub_cancel_left, ← sum_filter,
    filter_mem_eq_inter, univ_inter]
  rfl

private theorem two_triples (d : J) (hd : d ∈ six) :
    ∃ a b : J, ∀ i ∈ six, ∀ z : ZMod 3,
      (if i-a ∈ six then z else 0) - (if i-b ∈ six then z else 0) =
        (if i = d then z else 0) - (if i = 0 then z else 0) := by
  revert d
  decide +kernel

theorem constant_on_six (w : Frequency) (hw : w.Kills) (x : Word)
    (h : transform w.wave x = 0) (j : J) (sup : ∀ i, i-j ∉ six → x i = 0)
    (i : J) (mem : i-j ∈ six) : x i = x j := by
  obtain ⟨a, b, eq⟩ := two_triples _ mem
  have matchSites (t : J) :
      (if t-(j+a) ∈ six then x t else 0) - (if t-(j+b) ∈ six then x t else 0) =
      (if t = i then x t else 0) - (if t = j then x t else 0) := by
    by_cases m : t-j ∈ six
    · simpa only [sub_sub, sub_left_inj, sub_eq_zero] using eq _ m (x t)
    simp [sup t m]
  have ht := w.vanishes hw x h
  have z : test x (j+a) - test x (j+b) = 0 := by simp [ht]
  rw [read_test, read_test, ← sum_sub_distrib] at z
  simp_rw [matchSites, sum_sub_distrib] at z
  simpa [sub_eq_zero] using z

theorem opposite_six (w : Frequency) (hw : w.Kills) :
    ∑ a ∈ six, w.wave (-a) = 1 := by
  have dis : Disjoint six (residues.image Neg.neg) := by decide
  have cov : six ∪ residues.image Neg.neg = univ := by decide
  have h := w.sum_zero
  rw [← cov, sum_union dis, show ∑ a ∈ six, w.wave a = 0 from hw, zero_add,
    sum_image (Function.Injective.injOn neg_injective)] at h
  rw [six, sum_insert (by decide : (0 : J) ∉ residues), neg_zero, w.zero, h, add_zero]

end ConductorDescent.FortyFour
