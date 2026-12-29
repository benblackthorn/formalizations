module

public import Order25ActorBridge
public import Order25TameRow
public import Order25QuarterLines
import Order25NegFixed
import Order25QuarterFixed

/-! Sum fixed phase counts over the invariant direction assignments for a reflection or quarter
turn with every fibre fixed. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.CountAct
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open Module
open scoped Classical
open LegendrePairs.Order25.Lines.Orbit (clock mass stable_iff)

/-- With fibres fixed, each normalized direction must be invariant under the row action. -/
def stillKeys (r : Equiv.Perm F) :
    {L : Labels // ∀ k, normal (r.trans (L k).val) = L k} ≃ Chosen (r,translation 0) :=
  labels (r,translation 0) (fun L => ∀ k, normal (r.trans (L k).val) = L k) (by
    intro L
    rw [stable_iff]
    simp only [clock_idle])

theorem straight {A : Type} [AddCommGroup A] [Module F A]
    (L : Labels) (S : TameRow.Frame L A)
    (r : Equiv.Perm F) (hz : r 0 = 0)
    (h : ∀ (d : F → W) (k s : F), (TameRow.actRows S d k).val s = (d k).val (r s)) :
    mass (r,translation 0) L = 5 ^ finrank F ↥(TameRow.Stationary S) := by
  refine at_origin (r,translation 0) L (TameRow.actRows S) (TameRow.allowed S) hz ?_
  intro d k s
  rw [clock_idle]
  exact h d k s

theorem negative_zero : score (Reversal.negRow,translation 0) = 500000 := by
  let u : Reversal.Layout ≃ Chosen (Reversal.negRow,translation 0) := stillKeys _
  refine (via _ u (fun L => 5 ^ finrank F ↥(TameRow.Stationary (Reversal.frame L))) ?_).trans
    Reversal.mass.2
  intro L
  exact straight L.val (Reversal.frame L) Reversal.negRow
    (by change -(0:F) = 0; exact neg_zero) (Reversal.actor_label L)

theorem quarter_zero (m : Quarter.Mult) : score (Quarter.perm m,translation 0) = 4000 := by
  let u : Quarter.Layout m ≃ Chosen (Quarter.perm m,translation 0) := stillKeys _
  refine (via _ u (fun L => 5 ^ finrank F ↥(TameRow.Stationary (Quarter.frame m L))) ?_).trans
    (Quarter.mass m).2
  intro L
  exact straight L.val (Quarter.frame m L) (Quarter.perm m)
    (by change m.val * 0 = 0; exact mul_zero _) (Quarter.actor_label m L)

end Order25.RowIncidence.Geometry.CountAct
