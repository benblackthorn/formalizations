module

public import ConductorDescent.Further.AtFortyFour.Masks.Masks
import ConductorDescent.Further.AtFortyFour.Fibres.Rigidity
import Mathlib.Tactic.FinCases

/-!
# A relation on four eleventh roots

Two translated six-sets suffice to isolate any chosen site of any
four-set. In characteristic three a signed sum of at most four eleventh
roots can therefore vanish only by cancellation at each root.
-/

public section

namespace ConductorDescent.FortyFour

open Finset

private abbrev same (a b i : J) : Prop := i = 0 ∨ (i-a ∈ six ↔ i-b ∈ six)

private theorem isolate_three (x y z : J) :
    ∃ a b : J, -a ∈ six ∧ -b ∉ six ∧ same a b x ∧ same a b y ∧ same a b z := by
  revert x y z
  decide +kernel

private theorem isolate_site (v : I → J) (c : I) :
    ∃ a b : J, v c - a ∈ six ∧ v c - b ∉ six ∧
      ∀ t, v t ≠ v c → (v t - a ∈ six ↔ v t - b ∈ six) := by
  obtain ⟨a,b,ha,hb,one,two,three⟩ := isolate_three
    (v (c+1)-v c) (v (c+2)-v c) (v (c+3)-v c)
  refine ⟨v c+a, v c+b, by simpa, by simpa, ?_⟩
  intro t ne
  rw [← sub_sub, ← sub_sub]
  have val : same a b (v t-v c) := by
    have all : ∀ i j : I, j = i ∨ j = i+1 ∨ j = i+2 ∨ j = i+3 := by decide
    rcases all c t with h | h | h | h <;> subst t
    · exact (ne rfl).elim
    · exact one
    · exact two
    exact three
  exact val.resolve_left (sub_ne_zero.mpr ne)

private theorem no_short (w : Frequency) (hw : w.Kills) (v : I → J) (x : Word)
    (sup : ∀ t, (∀ i, v i ≠ t) → x t = 0) (zero : transform w.wave x = 0) (c : I) :
    x (v c) = 0 := by
  obtain ⟨a, b, ha, hb, agree⟩ := isolate_site v c
  have cut (t : J) : (if t-a ∈ six then x t else 0) - (if t-b ∈ six then x t else 0) =
      if v c = t then x t else 0 := by
    by_cases ht : v c = t
    · subst t
      simp [ha,hb]
    by_cases out : ∀ i, v i ≠ t
    · simp [sup t out]
    push Not at out
    obtain ⟨i, rfl⟩ := out
    simp only [ite_eq_right ht, agree i (Ne.symm ht), sub_self]
  have h := w.vanishes hw x zero
  have diff : test x a - test x b = 0 := by simp [h]
  rw [read_test, read_test, ← sum_sub_distrib] at diff
  simpa only [cut, Fintype.sum_ite_eq] using diff

/-- A ternary word supported at `v d` with coefficient `u d` there. -/
def atSite (v : I → J) (u : I → ZMod 3) (d : I) (j : J) : ZMod 3 :=
  if v d = j then u d else 0

theorem short_relation (w : Frequency) (hw : w.Kills) (v : I → J)
    (u : I → ZMod 3) (i : I)
    (h : row (fun d => embed (u d) * w.wave (v d)) i = 0) (c : I) :
    row (fun d => if v d = v c then u d else 0) i = 0 := by
  have read (d : I) : transform w.wave (atSite v u d) = embed (u d) * w.wave (v d) := by
    simp [transform, atSite, apply_ite embed, ite_mul]
  have ht : transform w.wave (row (atSite v u) i) = 0 := by
    rw [transform_row]
    simp_rw [read, h]
  have sup (t : J) (out : ∀ j, v j ≠ t) : row (atSite v u) i t = 0 := by
    rw [row_apply]
    fin_cases i <;> simp [row, atSite, out]
  have eq := no_short w hw v _ sup ht c
  rw [row_apply] at eq
  exact eq

end ConductorDescent.FortyFour
