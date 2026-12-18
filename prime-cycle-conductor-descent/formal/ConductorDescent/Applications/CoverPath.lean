module

public import ConductorDescent.Applications.CoverPopulation
public import ConductorDescent.Applications.CoverWeights
import ConductorDescent.Applications.CoverLast
import ConductorDescent.Applications.DifferenceSpan

/-!
# No actual completion is pruned

Choose the largest site still missing. Each partial difference
support is contained in the final support, so the size test and
the lower bound on the chosen representative hold throughout.
-/

public section

namespace ConductorDescent.ThinProducts

open DifferenceTests

open Finset

/-- A completed pair of masks has reached both final tests. -/
@[expose]
def Reached (z x y : ZMod 29) (T : Finset (ZMod 29)) : Prop :=
  ∃ B M, Mask B T ∧ Records M (firstRow z x y) T ∧
    rejects z.val x.val y.val T.card B = true ∧
    large z.val x.val y.val (24 - T.card) (536870911 ^^^ M) = true

variable {B M lim k : ℕ} {z x y : ZMod 29} {S T U : Finset (ZMod 29)}

theorem prune (hr : Records M U S) (hs : S ⊆ T)
    (ht : (differenceSet U T).card ≤ 5 + T.card) : ¬5 + T.card < population M := by
  refine not_lt.mpr ((recorded_bound hr).trans ((card_le_card ?_).trans ht))
  intro d hd
  obtain ⟨i, hi, j, hj, rfl⟩ := mem_differenceSet.mp hd
  exact mem_differenceSet.mpr ⟨i, hs hi, j, hj, rfl⟩

theorem follow (hc : (differenceSet (firstRow z x y) T).card ≤ 5 + T.card)
    (h : extend z.val x.val y.val T.card k lim B M = true)
    (hb : Mask B S) (hr : Records M (firstRow z x y) S) (hs : S ⊆ T)
    (hp : {0, 1, z} ⊆ S) (hk : (T \ S).card = k) (hl : ∀ i ∈ T \ S, i.val < lim) :
    Reached z x y T := by
  induction k generalizing S B M lim with
  | zero =>
    have he : T = S := Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hk)) hs
    subst T
    rw [extend, Bool.and_eq_true] at h
    exact ⟨B, M, hb, hr, h⟩
  | succ k ih =>
    obtain ⟨i, hi, h₁, h₂, h₃⟩ := last_site hp hk
    rw [extend] at h
    have hh := below_at h (hl i hi)
    obtain ⟨ht, hn⟩ := mem_sdiff.mp hi
    have hs' := insert_subset ht hs
    have h₄ := prune (hr.extend i) hs' hc
    have h₅ := not_used (z := z) (x := i) (fun hn' => hn (hp hn'))
    simp only [not_lt.mpr h₁, decide_false, h₅, h₄, Bool.false_or] at hh
    exact ih hh (hb.insert i) (hr.extend i) hs' (hp.trans (subset_insert _ _)) h₂ h₃

end ConductorDescent.ThinProducts
