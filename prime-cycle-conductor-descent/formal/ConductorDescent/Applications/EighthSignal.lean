module

public import ConductorDescent.Applications.EighthMasks
public import ConductorDescent.Applications.QuarterBuild

/-!
# Writing a finer difference as a signed sum

For an ordered list of six labels and a mask, the signed
multiplicity of a digit is the selected count minus the
unselected count. This holds also for repeated labels.
-/

public section

namespace ConductorDescent.Pentagon.Eighth

/-- The label in the indicated position of the sorted list. -/
@[expose]
def digit (x i : ℕ) : Digit 5 := (labels x).getD i 0

/-- The sign of one of the six slots. -/
@[expose]
def sign (m i : ℕ) : ℤ := if m.testBit i then 1 else -1

private theorem counted (p : ℕ → Bool) :
    ((List.range 6).countP p : ℤ) = ∑ i ∈ Finset.range 6, if p i then 1 else 0 := by
  generalize 6 = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, Nat.cast_add, ih, Finset.sum_range_succ]
    cases he : p n <;> simp [he]

private theorem contribution {x : ℕ} (hl : (labels x).length = 6) (m : ℕ) (d : Digit 5) :
    (((List.range 6).countP (fun i =>
      (labels x).getD i 0 == d.val && m.testBit i == true)) : ℤ) -
    ((List.range 6).countP (fun i =>
      (labels x).getD i 0 == d.val && m.testBit i == false)) =
      Quarter.signed (digit x) (sign m) 6 d := by
  rw [counted, counted, Quarter.signed, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hh : (digit x i).val = (labels x).getD i 0 :=
    ZMod.val_natCast_of_lt (labels_small (by rw [hl]; exact Finset.mem_range.mp hi))
  rw [← hh]
  by_cases hd : digit x i = d <;> cases hm : m.testBit i <;>
    simp [sign, hm, (ZMod.val_injective (5*5)).eq_iff, hd]

theorem signed_difference {f g : Digit 5 → ℕ} (hf : ∑ d, f d = 3) (hg : ∑ d, g d = 3) :
    ∃ m ∈ masks, (fun d => (f d : ℤ) - g d) =
      Quarter.signed (digit (encode (f+g))) (sign m) 6 := by
  have hl := slots_size hf hg
  have hs := slots_labels hf hg
  have h : (labels (encode (f+g))).length = 6 := by rw [← hs, List.length_map, hl]
  obtain ⟨m,hm,hb⟩ := chosen hl (slots_count hf g)
  refine ⟨m,hm,funext fun d => ?_⟩
  rw [← contribution h, matching hl hs hb, matching hl hs hb, slots_at, slots_at]
  rfl

end ConductorDescent.Pentagon.Eighth
