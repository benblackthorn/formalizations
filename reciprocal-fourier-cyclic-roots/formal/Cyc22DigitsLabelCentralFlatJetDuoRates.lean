module

public import Cyc22DigitsLabelCentralFlatJetDuoFourWord

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- The index is to be fixed by the columns and held fixed
for all omitted triples. 0: no shift; 1 and 2: the two
oriented axial splits; 3 and 4: the two oblique splits. -/
@[expose] def driftRate (i : Fin 5) (y t : Labels) : Prop :=
  let d := mean t - mean y
  match i.val with
  | 0 => mean t = mean y
  | 1 => sqr y = 6*d^2 ∨ sqr y = 9*d^2
  | 2 => cub y = (-1)*d^3 ∨ cub y = (-8)*d^3
  | 3 => cub y = (-1)*d^3 ∨ cub y = (-5)*d^3
  | _ => cub y = 2*d^3

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold
  renaming undo_cube → cube_recover

/-- Seventh power of the quotient giving a cube root modulo eleven. -/
abbrev inverseCube (a r : F) := (r/a)^7

theorem drift_cube {a r d : F} (ha : a ≠ 0) (he : r = a*d^3) :
    d = inverseCube a r := by
  rw [inverseCube,he,mul_comm a,mul_div_cancel_right₀ _ ha,cube_recover]

theorem drift_fifth {d : F} (hd : d ≠ 0) : (d^2)^5 = 1 := by
  rw [← pow_mul]
  exact ZMod.pow_card_sub_one_eq_one hd

/-- Mixing the two square classes does not double the
number of possible radii. -/
theorem drift_radius {Q d : F} (hq : Q ≠ 0) (he : Q = 6*d^2 ∨ Q = 9*d^2) :
    d^2 = Q / (if Q^5 = 1 then 9 else 6) := by
  have hd : d ≠ 0 := by
    rintro rfl
    apply hq
    rcases he with a|a <;> rw [a] <;> decide
  rcases he with a|a
  · have h : Q^5 ≠ 1 := by rw [a,mul_pow,drift_fifth hd]; decide
    rw [ite_eq_right h,a,mul_comm (6 : F),mul_div_cancel_right₀ _ (by decide)]
  have h : Q^5 = 1 := by rw [a,mul_pow,drift_fifth hd]; decide
  rw [ite_eq_left h,a,mul_comm (9 : F),mul_div_cancel_right₀ _ (by decide)]

theorem two_roots (Q : F) : ∃ r : F, ∀ d : F, d^2 = Q → d = r ∨ d = -r := by
  by_cases he : ∃ x : F, x^2 = Q
  · obtain ⟨x,hx⟩ := he
    refine ⟨x,fun d hd => ?_⟩
    have hz : (d-x)*(d+x) = 0 := by rw [show (d-x)*(d+x) = d^2-x^2 by ring,hd,hx,sub_self]
    exact (mul_eq_zero.mp hz).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
  exact ⟨0,fun d hd => False.elim (he ⟨d,hd⟩)⟩

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
