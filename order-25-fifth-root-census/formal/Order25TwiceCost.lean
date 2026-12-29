module

public import Order25ActorBridge
public import Order25TwiceCharge
public import Order25LinesSilent
public import Order25LinesBelts
import Order25LinesTameMass

/-! Identify the fixed-phase cost from the recurrence for stable directions. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Twice
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open CountAct
open scoped Classical
open LegendrePairs.Order25.Lines.Orbit (Stable twice mass)
open LegendrePairs.Order25.Lines.Orbit.Tame (spinTwo spinTwo_key mass_two)

variable (q : {u : F // u ≠ 0})

theorem original_row : Quarter.perm Quarter.twice = twice := by
  apply Equiv.ext
  intro s
  rfl

/-- Identify the direction recurrence with stability under row doubling and fibre scaling. -/
def readback : Pattern q.val ≃ Chosen (twice,q,0) :=
  labels (twice,q,0) (fun L => ∀ k, paint (L (q.val*k)) = L k) (by
    intro L
    change (∀ k, normal ((Quarter.perm Quarter.twice).trans (L (q.val*k)).val) = L k) ↔
      Stable (spinTwo q).actor L
    rw [original_row,spinTwo_key])

theorem test (L : Labels) : (spinTwo q).Extra L ↔ Correct q.val L := by
  change ((∀ k : F, k ≠ 0 → L k = L 1) ∧ q.val*(L 1).val (2*1) = 1) ↔ _
  rw [mul_one]; rfl

theorem matching (hne : q.val ≠ 1) (x : Pattern q.val) :
    mass (twice,q,0) (readback q x).val = charge q.val x.val := by
  have hs : Stable (spinTwo q).actor x.val := (readback q x).property
  change mass (spinTwo q).actor x.val = _
  rw [mass_two q hne x.val hs,charge]
  by_cases h : Correct q.val x.val
  · simp only [ite_eq_left ((test q x.val).mpr h),ite_eq_left h]
  · have hm : ¬(spinTwo q).Extra x.val := fun h' => h ((test q x.val).mp h')
    simp only [ite_eq_right hm,ite_eq_right h]

theorem centered (hne : q.val ≠ 1) :
    score (twice,q,0) = if q.val=4 then 1000 else 500 :=
  (via (twice,q,0) (readback q) (fun x => charge q.val x.val) (matching q hne)).trans
    (sum q.val q.property hne)

end Order25.RowIncidence.Geometry.Twice
