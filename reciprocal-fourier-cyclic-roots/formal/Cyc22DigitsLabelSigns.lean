module

public import Cyc22DigitsLabelWidths
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Digits.Tie

open C22Incidence
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {U : Shore} (V : Shore) (S : Split (p := 11) U)
variable (c : Fin S.a ⊕ Fin S.b → F)

/-- Polynomial built from the first block of coefficients. -/
@[expose] def evenPoly := poly (fun i : Fin S.a => c (Sum.inl i))
/-- Polynomial built from the second block of coefficients. -/
@[expose] def oddPoly := poly (fun i : Fin S.b => c (Sum.inr i))

theorem at_column (hu : U.card ≤ 11)
    (h : ∑ i, c i • (leading V S).row i = 0) (j : ↥V) :
    (evenPoly S c).eval ((j.val.val % 11 : ℕ) : F) +
    (oddPoly S c).eval ((j.val.val % 11 : ℕ) : F) * (-1)^(j.val.val%2) = 0 := by
  have hs := S.card.le.trans hu
  rw [evenPoly,oddPoly,value (Nat.le_of_add_right_le hs),value (Nat.le_of_add_left_le hs),
    Finset.sum_mul]
  have he := congrFun h j
  rw [Finset.sum_apply,Fintype.sum_sum_type] at he
  simp only [Pi.smul_apply,smul_eq_mul] at he
  simp only [mul_assoc]
  exact he

/-- The sign is the physical column parity before reduction.
The two key sets may share residues. -/
theorem at_key (hu : U.card ≤ 11)
    (h : ∑ i, c i • (leading V S).row i = 0) (s : Fin 2) (x : F)
    (hx : x ∈ keys V s) :
    (evenPoly S c).eval x + (oddPoly S c).eval x * (-1)^s.val = 0 := by
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hv,hp⟩ := Finset.mem_filter.mp hj
  have he : j.val%2 = s.val := congrArg Fin.val hp
  have hr : ((j.val%11 : ℕ) : F) = c22ActualSiteResidue j := by
    rw [← c22ActualSiteResidue_val,ZMod.natCast_zmod_val]
  rw [← hr,← he]
  exact at_column V S c hu h ⟨j,hv⟩

end C22Digits.Tie

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
