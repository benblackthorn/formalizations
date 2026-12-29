module

public import RFT41C14BoundaryPairs
public import RFT41C14BoundaryDegree

public section

/- The getter premise is entrywise, not a numerical or rank equality.
   It is deliberately separate from the physical degree theorem. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test.Marks
open RF.T41.Fourteen.PhysicalLength.Chirp
open Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
open scoped Classical

variable (q : ℂ) (J : Finset Mark)

open CyclicLocalizationFragment
open CyclicLocalizationFragment.LogChart
open RF.T41.Fourteen.PhysicalLength.Chirp.Isolate.Trim

theorem literal_getter (P : (U V : Mask) → Matrix ↥U ↥V ℂ)
    (read : ∀ (U V : Mask) (u : ↥U) (v : ↥V), P U V u v = q^(u.val.val*v.val.val)) :
    sum14 q = ∑ p : Mask × Mask, (-1:ℤ)^(p.1.card+p.2.card) *
      (14-(p.1.card:ℤ)-((P p.2 (p.1ᶜ)).rank:ℤ)) := by
  rw [table q]
  apply Finset.sum_congr rfl
  intro p _
  have e : P p.2 (p.1ᶜ) = square q p.2 (p.1ᶜ) :=
    funext fun u => funext fun v => (read _ _ u v).trans (indexed q _ _ u v).symm
  rw [e]
  rfl

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test.Marks
