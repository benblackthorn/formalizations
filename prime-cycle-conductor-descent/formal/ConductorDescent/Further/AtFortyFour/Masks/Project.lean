module

public import ConductorDescent.Further.AtFortyFour.Masks.Masks
import Mathlib.Tactic.FinCases

/-!
# Reading the four projections

After a common reflection, the test either has the same zeros on
all four fibres, or adding its value to a fibre gives a partner fibre.
-/

public section

namespace ConductorDescent.FortyFour

open Finset

/-- Choose which of the four sign rows the six-set test retains. -/
abbrev Route := I → Bool

/-- Keep the sign rows selected by `r` and transform back to the fibre coordinates. -/
@[expose]
def project (r : Route) (v : I → ZMod 3) (c : I) : ZMod 3 :=
  row (fun i => if r i then row v i else 0) c

/-- For any input the projected entries vanish together if one of them vanishes. -/
abbrev Single (r : Route) : Prop :=
  ∀ (v : I → ZMod 3) (c d : I), project r v c = 0 → project r v d = 0

/-- For each fibre, adding its projected entry gives the entry of a fixed partner for every
input. -/
abbrev Partner (r : Route) : Prop :=
  ∀ c : I, ∃ d : I, ∀ v : I → ZMod 3, v c + project r v c = v d

private abbrev Light (r : Route) :=
  (univ.filter fun i => r i = true).card ≤ 1 ∨
    ((univ.filter fun i => r i = true).card = 2 ∧ r 0 = false)

private theorem either_side (r : Route) : Light r ∨ Light (fun i => !r i) := by
  revert r
  decide +kernel

private theorem read_light (r : Route) (light : Light r) : Single r ∨ Partner r := by
  revert r
  decide +kernel

private theorem split_sum (x : Word) (j : J) :
    test x j + test (flip x) (-j) = x j + ∑ i, x i := by
  have dis : Disjoint six (residues.image Neg.neg) := by decide
  have cov : six ∪ residues.image Neg.neg = univ := by decide
  have hs := Equiv.sum_comp (Equiv.addLeft j) x
  simp only [Equiv.coe_addLeft] at hs
  conv_lhs at hs => rw [← cov, sum_union dis, sum_image (Function.Injective.injOn neg_injective)]
  rw [← hs, test, test]
  conv_lhs => rhs; rw [six, sum_insert (by decide : (0 : J) ∉ residues)]
  simp only [flip, neg_add, neg_neg, add_zero, add_left_comm, add_comm]

private theorem test_row (x : I → Word) (c : I) (j : J) :
    test (row x c) j = row (fun t => test (x t) j) c := by
  fin_cases c <;> simp only [test, row, Fin.isValue, Pi.add_apply, Pi.sub_apply,
    sum_add_distrib, sum_sub_distrib]

private theorem flip_row (x : I → Word) (c : I) :
    flip (row x c) = row (fun t => flip (x t)) c := by
  funext j
  rw [row_apply]
  exact row_apply x c (-j)

private theorem zero_weight {x : I → Word} (h : ∀ t, ∑ j, x t j = 0) (i : I) :
    ∑ j, row x i j = 0 := by
  fin_cases i <;> simp [row, sum_add_distrib, sum_sub_distrib, h]

/-- One choice per sign row, shared by the two masks. -/
@[expose]
def Matches (m : Masks) (r : Route) : Prop :=
  ∀ a i, test (row (m a) i) = if r i then row (m a) i else 0

theorem Matches.value {m : Masks} {r : Route} (h : Matches m r)
    (a : Bool) (c : I) (j : J) :
    test (m a c) j = project r (fun t => m a t j) c := by
  have eq (i : I) : row (fun t => test (m a t) j) i =
      if r i then row (fun t => m a t j) i else 0 := by
    rw [← test_row, h, ite_apply, Pi.zero_apply, row_apply]
  rw [project, ← funext eq, row_inverse]

/-- Reflect the eleven-cycle coordinate in every fibre of both masks. -/
@[expose]
def mirrored (m : Masks) (a : Bool) (c : I) : Word := flip (m a c)

theorem Matches.opposite {m : Masks} {r : Route} (h : Matches m r)
    (wt : ∀ a t, ∑ j, m a t j = 0) : Matches (mirrored m) (fun i => !r i) := by
  intro a i
  funext j
  have eq := split_sum (row (m a) i) (-j)
  rw [zero_weight (wt a), add_zero, h, neg_neg] at eq
  unfold mirrored
  rw [ite_apply, ← flip_row]
  cases e : r i <;> simp [e, flip, row_apply] at eq ⊢
  all_goals exact eq

private theorem route {k : Bool} {m : Masks} (h : Vanishing k m) : ∃ r, Matches m r := by
  obtain ⟨w, hw⟩ := Frequency.chosen
  have each (i : I) : ∃ b : Bool, ∀ a,
      test (row (m a) i) = if b then row (m a) i else 0 := by
    rcases h.oriented w i with left | right
    · exact ⟨false, fun a => w.vanishes hw _ (left a)⟩
    refine ⟨true, fun a => ?_⟩
    have z : test (flip (row (m a) i)) = 0 := w.vanishes hw _ (by
      rw [transform_flip, right])
    funext j
    have eq := split_sum (row (m a) i) j
    rw [zero_weight (h.weight a), z, Pi.zero_apply, add_zero, add_zero] at eq
    exact eq
  choose r hr using each
  exact ⟨r, fun a i => hr i a⟩

/-- A common sign-row choice for which projected zeros agree or the fibres have partners. -/
abbrev Oriented (m : Masks) : Prop :=
  ∃ r, Matches m r ∧ (Single r ∨ Partner r)

theorem Vanishing.orient {k : Bool} {m : Masks} (h : Vanishing k m) :
    Oriented m ∨ Oriented (mirrored m) := by
  obtain ⟨r, hr⟩ := route h
  rcases either_side r with l | l
  · exact Or.inl ⟨r, hr, read_light r l⟩
  exact Or.inr ⟨_, hr.opposite h.weight, read_light _ l⟩

end ConductorDescent.FortyFour
