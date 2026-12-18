module

public import ConductorDescent.Applications.FourRead
import ConductorDescent.Applications.FourVerify

/-!
# The separating site excludes an inner mask

If the inner mask solves the equation, multiply it by the
proposed circulant on that row. The output agrees with the
reference on outer sites and has at most one other value.
-/

public section

namespace ConductorDescent.FourBlocks

open DigitCheck Triples

variable {a i : ℕ} {B : Part}

private theorem scalar (hi : i < span) (ho : irregular a = 0) (t : ZMod 29) :
    atRow i (action a) t = (action a 1).atBit i + if t = 0 then (scale a).atBit i else 0 := by
  have hn : ¬(irregular a).testBit i = true := by rw [ho, Nat.zero_testBit]; decide
  rw [irregular, Nat.testBit_and, mask_bit hi, Bool.true_and, Plane.anyBit_iff] at hn
  have hs := fun he => hn ⟨_, t.val_lt, he⟩
  rw [at_nonzero, ne_eq, at_diff, sub_eq_zero, at_plus] at hs
  have he := not_not.mp hs
  rw [atRow, he]
  simp only [ZMod.val_eq_zero]
  split
  · rfl
  rw [at_blank]

private theorem consequence (hi : i < span) (hsz : a + i < rows) (ho : irregular a = 0) {c : ZMod 5}
    (he : product (kernel (ink (pick (item (a + i)) 1)) (ink (pick (item (a + i)) 2))) (ink B) =
      source (ink (pick (item (a + i)) 1)) (ink (pick (item (a + i)) 2)) - uniform c) :
    ∃ d, ∀ t, atRow i (result a) t = d + (scale a).atBit i * ink B t := by
  have hm := congrArg (product (atRow i (multiplier a))) he
  rw [← product_assoc, ← row_action hi hsz, product_sub, ← row_result hi hsz,
    product_uniform, eq_sub_iff_add_eq] at hm
  refine ⟨(∑ x, ink B x) * (action a 1).atBit i + (∑ x, atRow i (multiplier a) x) * c, ?_⟩
  intro t
  rw [← hm, Pi.add_apply, product_scalar (scalar hi ho), uniform, add_right_comm]

private theorem outer_iff (hi : i < span) (hsz : a + i < rows) {j : ℕ} (hj : j < 29) :
    (forbidden a j).testBit i = true ↔
      ↑j ∈ pick (item (a + i)) 1 ∨ ↑j ∈ pick (item (a + i)) 2 := by
  rw [forbidden, Nat.testBit_or, Bool.or_eq_true, ← row_pick hi hsz, ← row_pick hi hsz,
    ZMod.val_natCast_of_lt hj]

private theorem reference_eq {d : ZMod 5}
    (h : ∀ j < 29, (forbidden a j).testBit i = true → (result a j).atBit i = d)
    {n : ℕ} (hn : n ≤ 29) (hh : ∃ j < n, (forbidden a j).testBit i = true) :
    (reference a n).atBit i = d := by
  induction n with
  | zero => simp at hh
  | succ n ih =>
    rw [reference, at_select]
    split
    · exact h n hn ‹_›
    obtain ⟨j, hj, he⟩ := hh
    have hne : j ≠ n := by rintro rfl; contradiction
    exact ih (by omega) ⟨j, by omega, he⟩

private theorem excluded (hi : i < span) (hsz : a + i < rows) (ho : irregular a = 0)
    (hw : witnesses a = DigitCheck.mask span) (ha : (pick (item (a + i)) 1).Nonempty) :
    ¬Solvable (pick (item (a + i)) 1) (pick (item (a + i)) 2) := by
  rintro ⟨B, _, hb, he⟩
  obtain ⟨d, hd⟩ := consequence hi hsz ho he
  have h (j : ℕ) (hj : j < 29) :
      (result a j).atBit i = d + (scale a).atBit i * ink B j := by
    simpa only [atRow, ZMod.val_natCast_of_lt hj] using hd j
  obtain ⟨t, ht⟩ := ha
  have ht' : (forbidden a t.val).testBit i = true := by
    rw [outer_iff hi hsz t.val_lt, ZMod.natCast_zmod_val]
    exact .inl ht
  have hr : (reference a 29).atBit i = d := by
    refine reference_eq ?_ le_rfl ⟨_, t.val_lt, ht'⟩
    intro j hj hx
    simp [h j hj, ink, hb j ((outer_iff hi hsz hj).mp hx)]
  have hs := mask_bit hi
  rw [← hw, witnesses, Nat.testBit_and, Bool.and_eq_true, Plane.anyBit_iff] at hs
  obtain ⟨_, j, hj, hy⟩ := hs
  simp only [separates, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or,
    Bool.or_eq_true, at_nonzero, at_diff, hr, h j hj, add_sub_cancel_left] at hy
  by_cases hm : (j : ZMod 29) ∈ B
  · have hf := mt (hb j) (not_not.mpr hm)
    simp [ink, hm, outer_iff hi hsz hj, hf] at hy
  simp [ink, hm] at hy

theorem impossible (hi : i < rows) (ha : (pick (item i) 1).Nonempty) :
    ¬Solvable (pick (item i) 1) (pick (item i) 2) := by
  obtain ⟨a, j, rfl, hj, ho, hw⟩ := locate hi
  exact excluded hj hi ho hw ha

end ConductorDescent.FourBlocks
