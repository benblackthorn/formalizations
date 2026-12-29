module

public import Order25ActorBridge
public import Order25CrossLines
import Order25ActorStill
import Order25CrossMass

/-! A nonzero translation of the fibres restricts the fixed directions for a reflection or a
quarter turn. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.CountAct
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open Module
open scoped Classical
open LegendrePairs.Order25.Lines.Orbit (clock stable_iff)

/-- Test stability by shifting each fibre by e and renormalizing after the row permutation. -/
def movedKeys (r : Equiv.Perm F) (e : F) :
    Cross.Stable r e ≃ Chosen (r,translation e) :=
  labels (r,translation e) (fun L => ∀ k, Cross.image r (L (k+e)) = L k) (by
    intro L
    rw [stable_iff]
    simp only [Cross.image,clock_add])

theorem negative_moved (e : F) (he : e ≠ 0) :
    score (Reversal.negRow,translation e) = 50 := by
  refine (via _ (movedKeys Reversal.negRow e)
    (fun L => 5 ^ finrank F ↥(Cross.negFixed e he L)) ?_).trans (Cross.neg_mass e he)
  intro L
  refine at_origin (Reversal.negRow,translation e) L.val (Cross.raw (Cross.negFrame e L) e)
    (Cross.preserves (Cross.negFrame e L) (Cross.sole _ e Cross.negPeriod he L) e)
    (by change -(0:F) = 0; exact neg_zero) ?_
  intro d k s
  rw [clock_add]
  exact Cross.neg_label e L d k s

theorem quarter_moved (m : Quarter.Mult) (e : F) (he : e ≠ 0) :
    score (Quarter.perm m,translation e) = 10 := by
  refine (via _ (movedKeys (Quarter.perm m) e)
    (fun L => 5 ^ finrank F ↥(Cross.qFixed e m he L)) ?_).trans (Cross.q_mass e m he)
  intro L
  refine at_origin (Quarter.perm m,translation e) L.val (Cross.raw (Cross.qFrame e m L) e)
    (Cross.preserves (Cross.qFrame e m L) (Cross.sole _ e (Cross.quarterPeriod m) he L) e)
    (by change m.val * 0 = 0; exact mul_zero _) ?_
  intro d k s
  rw [clock_add]
  exact Cross.q_label e m L d k s

theorem negative_translation (e : F) :
    score (Reversal.negRow,translation e) = if e=0 then 500000 else 50 := by
  by_cases he : e = 0
  · rw [ite_eq_left he,he]
    exact negative_zero
  · rw [ite_eq_right he]
    exact negative_moved e he

theorem quarter_translation (m : Quarter.Mult) (e : F) :
    score (Quarter.perm m,translation e) = if e=0 then 4000 else 10 := by
  by_cases he : e = 0
  · rw [ite_eq_left he,he]
    exact quarter_zero m
  · rw [ite_eq_right he]
    exact quarter_moved m e he

end Order25.RowIncidence.Geometry.CountAct
