module

public import ConductorDescent.Interval.BinaryHeights

/-!
# Counting products at the two signs

Every nonidentity lag of the binary example has both signs twice at
each outside difference and four times at difference zero. Changing the
height sign of only the second row breaks that equality.
-/

public section

namespace ConductorDescent.Interval

namespace BinaryHeights

/-- True for a negative lag product in row b. The added occurrence contributes false. -/
@[expose] def edge (t : Time) (b : Bool) (i : Option Time) : Bool :=
  i.elim false (fun x => bit b x != bit b (x * t))

/-- Sign bit for each occurrence in the two corrected rows at lag t. -/
@[expose] def code (t : Time) : Occ → Bool := Sum.elim (edge t false) (edge t true)

private theorem product (a b : Bool) : sign a * star (sign b) = sign (a != b) := by
  cases a <;> cases b <;> simp [sign]

private theorem actual (t : Time) (i : Occ) :
    correctedList P.1 P.2 t i = sign (code t i) := by
  rcases i with (_ | x) | (_ | x)
  · rfl
  · exact product _ _
  · rfl
  · exact product _ _

/-- Multiplicity of sign bit v at height difference d in the pooled list. -/
@[expose] def bin (V : SiteHeights Time) (t : Time) (d : ℤ) (v : Bool) : ℕ :=
  (Finset.univ.filter fun i => heightDifference V t i = d ∧ code t i = v).card

theorem lookup (V : SiteHeights Time) (t : Time) (d : ℤ) (v : Bool) :
    heightCount P V t d (sign v) = bin V t d v := by
  unfold heightCount bin
  apply congrArg Finset.card
  ext i
  simp only [Finset.mem_filter, actual, separate.eq_iff]

private theorem table : ∀ t : Time, t ≠ 1 → ∀ b,
    bin U t (-1) b = 2 ∧ bin U t 0 b = 4 ∧ bin U t 1 b = 2 := by decide

private theorem range : ∀ (t : Time) (i : Occ),
    -1 ≤ heightDifference U t i ∧ heightDifference U t i ≤ 1 := by decide

private theorem outside (t : Time) {d : ℤ} (h : d < -1 ∨ 1 < d) (b : Bool) :
    bin U t d b = 0 := by
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
  intro i mem
  have hd := (Finset.mem_filter.mp mem).2.1
  have hi := range t i
  omega

theorem balance (t : Time) (ne : t ≠ 1) (d : ℤ) (z : ℂ) (hz : z ∈ roots 2)
    (w : ℂ) (hw : w ∈ roots 2) :
    heightCount P U t d z = heightCount P U t d w := by
  obtain ⟨a, rfl⟩ := both hz
  obtain ⟨b, rfl⟩ := both hw
  rw [lookup, lookup]
  by_cases h : d < -1 ∨ 1 < d
  · rw [outside t h, outside t h]
  have t₁ := table t ne a
  have t₂ := table t ne b
  rcases (show d = -1 ∨ d = 0 ∨ d = 1 by omega) with rfl|rfl|rfl <;> omega

/-- In the pooled corrected list, both signs occur with multiplicities 2, 4, 2. -/
theorem counts (t : Time) (ne : t ≠ 1) (z : ℂ) (hz : z ∈ roots 2) :
    heightCount P U t (-1) z = 2 ∧ heightCount P U t 0 z = 4 ∧
    heightCount P U t 1 z = 2 := by
  obtain ⟨b, rfl⟩ := both hz
  rw [lookup, lookup, lookup]
  exact table t ne b

/-- The sign change leaves all four products of difference minus one negative. -/
theorem reversed :
    let V := (U.1, -U.2)
    let t : Time := Multiplicative.ofAdd 1
    heightCount P V t (-1) 1 = 0 ∧ heightCount P V t (-1) (-1) = 4 := by
  intro V t
  change heightCount P V t (-1) (sign false) = 0 ∧ heightCount P V t (-1) (sign true) = 4
  rw [lookup, lookup]
  exact (by decide : bin (U.1, -U.2) (Multiplicative.ofAdd 1) (-1) false = 0 ∧
    bin (U.1, -U.2) (Multiplicative.ofAdd 1) (-1) true = 4)

/-- The lag-one counts disagree after changing just the second height sign. -/
theorem contrast : (P, (U.1, -U.2)) ∉ successfulAssignments 2 Time := by
  intro hp
  let t : Time := Multiplicative.ofAdd 1
  have eq := hp.2.2 t (by decide) (-1) _ (squares true) _ (squares false)
  exact (by decide : (4 : ℕ) ≠ 0) (reversed.2.symm.trans (eq.trans reversed.1))

end BinaryHeights

end ConductorDescent.Interval
