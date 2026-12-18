module

public import ConductorDescent.Applications.LowRows
import ConductorDescent.Applications.NativeTotal
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod

/-!
# Counting wide rows by their class sizes

Write the zero class size as four plus a multiple of five, and all
other sizes as multiples of five. Each quotient lies between zero
and three. Sum the elementary choice bound over the profiles with
at least three positive class sizes.
-/

public section

namespace ConductorDescent.Nineteen.Low

/-- The five quotients of the class sizes by five. -/
abbrev Profile := Fin 4 × Fin 4 × Fin 4 × Fin 4 × Fin 4

/-- The list of digits in their numerical order. -/
def digits : List (ZMod 5) := [0, 1, 2, 3, 4]

/-- Sizes determined by a profile. -/
def size (p : Profile) (d : ZMod 5) : ℕ :=
  if d = 0 then 4 + 5*p.1.val else if d = 1 then 5*p.2.1.val else
  if d = 2 then 5*p.2.2.1.val else if d = 3 then 5*p.2.2.2.1.val else 5*p.2.2.2.2.val

/-- Every profile contributing to the count. -/
def profiles : Finset Profile := Finset.univ.filter fun p =>
  (digits.map (size p)).sum = 19 ∧ 2 < (digits.map (fun d => if size p d = 0 then 0 else 1)).sum

/-- Profile of a given word. -/
def profile (u : Word) : Profile :=
  let q (d) : Fin 4 := ⟨(sites u d).card / 5 % 4, by omega⟩
  (q 0, q 1, q 2, q 3, q 4)

theorem size_profile {u : Word} (h : Good u) (d : ZMod 5) :
    size (profile u) d = (sites u d).card := by
  have ht (a : ZMod 5) :
      (if a = 0 then 4 else 0) + 5*((sites u a).card/5%4) = (sites u a).card := by
    have hn : (sites u a).card ≤ 19 := by simpa only [ZMod.card] using (sites u a).card_le_univ
    have hd := h a
    by_cases he : a = 0 <;> simp [he] at hd hn ⊢ <;> omega
  have he : ∀ a : ZMod 5, a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by decide
  rcases he d with rfl | rfl | rfl | rfl | rfl
  · exact ht 0
  · exact (Nat.zero_add _).symm.trans (ht 1)
  · exact (Nat.zero_add _).symm.trans (ht 2)
  · exact (Nat.zero_add _).symm.trans (ht 3)
  exact (Nat.zero_add _).symm.trans (ht 4)

private theorem five (f : ZMod 5 → ℕ) : (digits.map f).sum = ∑ d, f d := by
  let g : Fin 5 → ℕ := f
  change _ = ∑ d, g d
  rw [Fin.sum_univ_succ, Fin.sum_univ_four]
  change (f 0 + (f 1 + (f 2 + (f 3 + (f 4 + 0))))) = f 0 + (f 1 + f 2 + f 3 + f 4)
  omega

theorem good_profile {u : Word} (h : Good u) (hw : Wide u) : profile u ∈ profiles := by
  rw [profiles, Finset.mem_filter, five, five]
  simp only [size_profile h]
  refine ⟨Finset.mem_univ _, ?_, ?_⟩
  · simp only [sites, Finset.card_filter]
    rw [Finset.sum_comm]
    simp [ZMod.card]
  have he : Finset.univ.image u = Finset.univ.filter fun d => (sites u d).card ≠ 0 := by
    ext d
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      ← Nat.pos_iff_ne_zero, Finset.card_pos, Finset.Nonempty, site_iff]
  unfold Wide at hw
  rw [he, Finset.card_filter] at hw
  simpa only [ne_eq, ite_not] using hw

private theorem total : ∑ p ∈ profiles, fills (size p) digits = 632215584 * 19 := by
  decide +kernel

theorem wide_bound (S : Finset Word) (h : ∀ u ∈ S, Good u ∧ Wide u) :
    S.card ≤ 632215584 * 19 := by
  have hm : (S : Set Word).MapsTo profile profiles :=
    fun u hu => good_profile (h u hu).1 (h u hu).2
  rw [Finset.card_eq_sum_card_fiberwise hm, ← total]
  apply Finset.sum_le_sum
  intro p hp
  apply count_words _ _ (by decide) Finset.univ
  · rw [Finset.card_univ, ZMod.card]
    exact (Finset.mem_filter.mp hp).2.1.symm
  · intro u hu d _
    obtain ⟨hu', rfl⟩ := Finset.mem_filter.mp hu
    exact ⟨Finset.subset_univ _, (size_profile (h u hu').1 d).symm⟩
  simp

end ConductorDescent.Nineteen.Low
