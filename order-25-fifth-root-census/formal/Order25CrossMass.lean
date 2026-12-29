module
import Mathlib.LinearAlgebra.Dimension.Constructions

public import Order25CrossLines
public import Order25CrossSplit
public import Order25NegFixed
public import Order25QuarterFixed
import Order25CrossHead
import Mathlib.Algebra.Field.ZMod

/-! Compute the fixed phase contribution of row scaling combined with nonzero fibre
translation. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Cross
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open Module
open scoped Classical

variable (e : F)

/-- Regard the same label assignment as invariant under row negation alone. -/
@[expose]
def asNeg (L : Stable Reversal.negRow e) : Reversal.Layout :=
  ⟨L.val,image_alone _ e negPeriod L⟩

/-- The action of row negation on these labels with the two invariant pair averages. -/
abbrev negFrame (L : Stable Reversal.negRow e) := Reversal.frame (asNeg e L)
/-- Phase classes unchanged by negating the row coordinate and adding e to the fibre. -/
abbrev negFixed (he : e ≠ 0) (L : Stable Reversal.negRow e) :=
  Held (negFrame e L) (sole _ e negPeriod he L) e

theorem neg_label (L : Stable Reversal.negRow e) (d : F → W) (k s : F) :
    (raw (negFrame e L) e d k).val s = (d (k+e)).val (-s) := rfl

theorem neg_fourth (L : Stable Reversal.negRow e) : Fourth (negFrame e L) := by
  intro w
  apply Subtype.ext
  funext s
  change w.val (-(-(-(-s)))) = w.val s
  simp only [neg_neg]

theorem neg_rank (he : e ≠ 0) (L : Stable Reversal.negRow e) :
    finrank F ↥(negFixed e he L) = 2 := by
  have h := (leading (negFrame e L) (sole _ e negPeriod he L) e (neg_fourth e L) he).finrank_eq
  rw [finrank_prod,CommSemiring.finrank_self] at h
  exact h.symm

theorem neg_mass (he : e ≠ 0) :
    (∑ L : Stable Reversal.negRow e, (5:ℕ) ^ finrank F ↥(negFixed e he L)) = 50 := by
  have h : 2 * (5:ℕ)^2 = 50 := by decide
  simpa only [neg_rank,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,
    number Reversal.negRow e negPeriod negTwo he] using h

variable (m : Quarter.Mult)

/-- The stable labels are invariant under multiplication of the row argument by m alone. -/
@[expose]
def asQuarter (L : Stable (Quarter.perm m) e) : Quarter.Layout m :=
  ⟨L.val,image_alone _ e (quarterPeriod m) L⟩

/-- The row action of order four with mean over the four nonzero rows as invariant coordinate. -/
abbrev qFrame (L : Stable (Quarter.perm m) e) := Quarter.frame m (asQuarter e m L)
/-- Phase classes fixed by the combined row scaling and nonzero fibre translation. -/
abbrev qFixed (he : e ≠ 0) (L : Stable (Quarter.perm m) e) :=
  Held (qFrame e m L) (sole _ e (quarterPeriod m) he L) e

theorem q_label (L : Stable (Quarter.perm m) e) (d : F → W) (k s : F) :
    (raw (qFrame e m L) e d k).val s = (d (k+e)).val (m.val*s) := rfl

theorem q_fourth (L : Stable (Quarter.perm m) e) : Fourth (qFrame e m L) := by
  intro w
  apply Subtype.ext
  funext s
  exact congrArg w.val (quarterPeriod m s)

theorem q_rank (he : e ≠ 0) (L : Stable (Quarter.perm m) e) :
    finrank F ↥(qFixed e m he L) = 1 := by
  have h := (leading (qFrame e m L) (sole _ e (quarterPeriod m) he L) e
    (q_fourth e m L) he).finrank_eq
  rw [CommSemiring.finrank_self] at h
  exact h.symm

theorem q_mass (he : e ≠ 0) :
    (∑ L : Stable (Quarter.perm m) e, (5:ℕ) ^ finrank F ↥(qFixed e m he L)) = 10 := by
  have h : 2 * (5:ℕ)^1 = 10 := by decide
  simpa only [q_rank,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,
    number _ e (quarterPeriod m) (quarterTwo m) he] using h

end Order25.RowIncidence.Geometry.Cross
