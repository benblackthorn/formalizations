module

public import Cyc22EraseSegreCompareLetters
public import Cyc22EraseSegrePanelBarrier

public section

/- Original labelled saturated section versus one weighted fibre.
   H stores the negative product; the two inverse families are distinct. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
namespace Plane.Interior.Spread.Compare
open scoped BigOperators Classical

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q a t : ℂ}

/-- Inverse pencil charge embedded in the coefficient algebra. -/
@[expose] def weightInv (R : Type) [CommRing R] [Algebra ℂ R] (t : ℂ) (i : G) :=
  algebraMap ℂ R ((Pencil.charge t i)⁻¹)

theorem nonzero (ok : ev t barrier ≠ 0) (i : G) : Pencil.charge t i ≠ 0 := by
  have proper : ({i} : Finset G) ≠ Finset.univ := by
    intro eq
    have card := congrArg Finset.card eq
    rw [Finset.card_singleton,Finset.card_univ,ZMod.card] at card
    exact (show (1 : ℕ) ≠ 22 by decide) card
  obtain ⟨P,hP⟩ := barrier_divides (Finset.singleton_nonempty i) proper ∅
  intro dead
  apply ok
  rw [hP,map_mul,read_charge,total,Finset.sum_singleton,Finset.sum_empty,add_zero]
  rw [dead,zero_mul]

theorem compensate (R : Type) [CommRing R] [Algebra ℂ R] (ok : ev t barrier ≠ 0) (i : G) :
    weightInv R t i * Pencil.charge (algebraMap ℂ R t) i = 1 := by
  have cast : Pencil.charge (algebraMap ℂ R t) i =
      algebraMap ℂ R (Pencil.charge t i) := by
    rw [Pencil.charge,Pencil.charge,map_add,map_one,map_mul]; rfl
  rw [weightInv,cast,← map_mul,inv_mul_cancel₀ (nonzero ok i),map_one]

theorem X_read (q : ℂ) (ok : ev t barrier ≠ 0) (i : G) :
    X q t i = weightInv (Target q t) t 0 * (tensor q t).F i 0 := by
  let s := algebraMap ℂ (Target q t) t
  have y : Y q t 0 = 1 := by
    have e := (actual q t).time 0
    rwa [(actual q t).gauge,one_mul] at e
  change X q t i = weightInv (Target q t) t 0 *
    (X q t i * (Pencil.charge s 0 * Y q t 0))
  rw [y,mul_one,mul_left_comm,compensate _ ok,mul_one]

theorem Y_read (q : ℂ) (ok : ev t barrier ≠ 0) (i : G) :
    Y q t i = weightInv (Target q t) t i * (tensor q t).F 0 i := by
  let s := algebraMap ℂ (Target q t) t
  change Y q t i = weightInv (Target q t) t i *
    (X q t 0 * (Pencil.charge s i * Y q t i))
  rw [(actual q t).gauge,one_mul,← mul_assoc,compensate _ ok,one_mul]

theorem T_read (q t : ℂ) (j : G) : T q t j = -(tensor q t).H 0 j := by
  change T q t j = -(-(X q t 0 * T q t j))
  rw [(actual q t).gauge,one_mul,neg_neg]

end Plane.Interior.Spread.Compare
end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt
end
