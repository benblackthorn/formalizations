module

public import RFT41C14FourMark

public section

/- The width-four mixed rank result is on literal order-14 masks. It is independent of any
proposed arithmetic subtotal. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Four
open RF.T41.Cyclic RF.T41.Fourteen.Newton RF.T41.Fourteen.Newton.CRT
open scoped Classical

/-- A mask with two labels of each parity. -/
@[expose] def Quad (U : Side) : Prop := width U false=2 ∧ width U true=2
/-- A mask of given size with one label of the opposite parity. -/
@[expose] def Wing (t : ℕ) (e : Bool) (V : Side) : Prop := V.card=t ∧ width V (!e)=1
/-- The two parity layers project onto identical residues. -/
@[expose] def Same (U : Side) : Prop := keys U false = keys U true
/-- The two residue layers have equal sums. -/
@[expose] def Common (U : Side) : Prop := total (keys U false) = total (keys U true)
/-- The singleton of the wing is the mean of the other triple and belongs to it. -/
@[expose] def Pointed (e : Bool) (V : Side) : Prop := Marked (keys V e) (keys V (!e))

theorem profile {q : ℂ} (hq : IsPrimitiveRoot q 14) {X Y M N : Finset I}
    (hx : X.card=2) (hy : Y.card=2) (hm : 3 ≤ M.card) (hn : N.card=1) :
    Signed (-q) X Y M N ↔ X=Y ∨ total X=total Y ∧ Marked M N := by
  obtain ⟨n,rfl⟩ := singleton hn
  rw [at_singleton]
  by_cases ne : X=Y
  · subst Y
    exact iff_of_true (identical (seven_root hq) hx M n) (Or.inl rfl)
  · constructor
    · intro rel
      obtain ⟨_,m3,mem⟩ := signed_gap hq hx hy hm ne rel
      obtain ⟨a,b⟩ := (centered_iff (seven_root hq) hx hy ne m3 mem).mp rel
      exact Or.inr ⟨a,m3,mem,b⟩
    · rintro (eq|⟨a,m3,mem,b⟩)
      · exact (ne eq).elim
      · exact (centered_iff (seven_root hq) hx hy ne m3 mem).mpr ⟨a,b⟩

theorem four_card {U : Side} (a : Quad U) : U.card=4 := by
  have h := width_sum U false
  change width U false + width U true = U.card at h
  rw [a.1,a.2] at h
  exact h.symm

/-- Literal order, true long bit e. In the marked alternative equality
of totals is equality of the two dyad midpoints since 2 is invertible.
Coincident dyads have priority in the subsequent disjoint counting split. -/
theorem literal_rank {q : ℂ} (hq : IsPrimitiveRoot q 14)
    {t : ℕ} (ht : 4 ≤ t) {U V : Side} {e : Bool} (a : Quad U) (b : Wing t e V) :
    actual q (U,V) = if Same U ∨ Common U ∧ Pointed e V then 3 else 4 := by
  have su := four_card a
  have sum := width_sum V e
  have big : 3 ≤ width V e := by rw [b.1,b.2] at sum; omega
  have x := profile hq (X := keys U false) (Y := keys U true)
    (M := keys V e) (N := keys V (!e))
    (by rw [keys_card,a.1]) (by rw [keys_card,a.2])
    (by rw [keys_card]; exact big) (by rw [keys_card,b.2])
  have eq : actual q (U,V) < 4 ↔ Same U ∨ Common U ∧ Pointed e V := by
    rw [← su,signed_iff hq U V e]
    exact x
  have lo := paired_bound hq U V false e
  change min (width U false) (width V e) + min (width U true) (width V (!e)) ≤
      actual q (U,V) at lo
  rw [a.1,a.2,b.2] at lo
  have hi : actual q (U,V) ≤ U.card := by
    simpa [actual] using Matrix.rank_le_card_height (physical q U V)
  split_ifs with d
  · have drop := eq.mpr d
    omega
  · have nd : ¬ actual q (U,V) < 4 := fun h => d (eq.mp h)
    omega

/-- Quad and wing indicator for equal pairs or equal sums with a pointed wing. -/
@[expose] def arm (t : ℕ) (e : Bool) (U V : Side) : ℤ :=
  if Quad U ∧ Wing t e V then
    (if Same U ∨ Common U ∧ Pointed e V then 1 else 0) else 0

private theorem arm_value {q : ℂ} (hq : IsPrimitiveRoot q 14)
    {t : ℕ} (ht : 4 ≤ t) (e : Bool) (U V : Side) :
    arm t e U V = if Quad U ∧ Wing t e V then (defect (actual q) (U,V) : ℤ) else 0 := by
  unfold arm
  by_cases h : Quad U ∧ Wing t e V
  · simp only [ite_eq_left h]
    change _ = ((min U.card V.card - actual q (U,V) : ℕ) : ℤ)
    rw [four_card h.1,h.2.1,min_eq_left ht,literal_rank hq ht h.1 h.2]
    split_ifs <;> norm_num
  · simp only [ite_eq_right h]

/-- Combined indicators for the two possible wing orientations. -/
@[expose] def fronts (t : ℕ) (U V : Side) : ℤ := arm t false U V + arm t true U V

private theorem front_value {q : ℂ} (hq : IsPrimitiveRoot q 14)
    {t : ℕ} (ht : 4 ≤ t) (U V : Side) :
    fronts t U V =
      if Quad U ∧ V.card=t ∧ (width V false=1 ∨ width V true=1)
      then (defect (actual q) (U,V) : ℤ) else 0 := by
  rw [fronts,arm_value hq ht,arm_value hq ht]
  have s := width_sum V false
  change width V false + width V true = V.card at s
  unfold Wing Quad
  simp only [show (!true) = false from rfl,show (!false) = true from rfl]
  split_ifs <;> omega

theorem two_bits (U : Side) :
    ¬ OneResidue 2 U ↔ 0 < width U false ∧ 0 < width U true := by
  constructor
  · intro h
    exact ⟨mixed_width h false,mixed_width h true⟩
  · rintro ⟨a,b⟩ h
    obtain ⟨e,he⟩ := pure_bit h
    have k := width_of_bit he
    have s := width_sum U false
    change width U false + width U true = U.card at s
    cases e <;> omega

/-- Only t=4 has a reversed exceptional ordered orientation. Away
from both named profiles the sorted bound forces zero defect. -/
theorem mixed_four_cell {q : ℂ} (hq : IsPrimitiveRoot q 14)
    {t : ℕ} (ht : 4 ≤ t) (U V : Side) :
    mixedCell q 4 t (U,V) = fronts t U V + (if t=4 then fronts 4 V U else 0) := by
  rw [front_value hq ht,front_value hq (le_refl 4)]
  have s := width_sum U false
  have r := width_sum V false
  change width U false + width U true = U.card at s
  change width V false + width V true = V.card at r
  have h := sorted_rank hq U V
  change min (large U) (large V) + min (small U) (small V) ≤ actual q (U,V) at h
  unfold large small at h
  have rev : defect (actual q) (V,U) = defect (actual q) (U,V) := by
    change min V.card U.card - actual q (V,U) = min U.card V.card - actual q (U,V)
    rw [actual_swap,min_comm]
  rw [rev]
  have dd : defect (actual q) (U,V) = min U.card V.card - actual q (U,V) := rfl
  simp only [mixedCell,two_bits,Quad,dd]
  split_ifs <;> omega

end RF.T41.Fourteen.Rows.Four
