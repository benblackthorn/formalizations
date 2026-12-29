module

public import Cyc22DigitsLabelCentralFlatJetDuoDesign
import Mathlib.Tactic.IntervalCases

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField
  renaming normD → poles

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace DuoPlate

variable {X Z : DuoPlate} {u v h k : F} {N : Keys} {y t : Labels}
  {q : C22ProjectiveRoot} {b c i j : Bool}

/-- Product of the hole polynomial at the two double keys. -/
abbrev separate (s r a d : F) : F :=
  (s-r)^2*(a-1)+(s-r)*(d-a)*s+(d-a)^2

theorem separate_keys (m : Duo u v h k N) :
    separate (u+v) (h+k) (coeff u v) (coeff h k) ≠ 0 := by
  have he : separate (u+v) (h+k) (coeff u v) (coeff h k) =
      (u-h)*(u-k)*((v-h)*(v-k)) := by unfold separate coeff; ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr m.uh) (sub_ne_zero.mpr m.uk))
    (mul_ne_zero (sub_ne_zero.mpr m.vh) (sub_ne_zero.mpr m.vk))

/-- Admissible model indices and parameter values. -/
abbrev allowed (z : Fin 4) (r : F) :=
  (z = 0 ∧ (r = 2 ∨ r = -2)) ∨ (z = 2 ∧ (r = 1 ∨ r = -1 ∨ r = 3 ∨ r = -3))

/-- Nonzero, separation and product conditions on the two modeled coefficients. -/
abbrev survives (g : Model) (r : F) :=
  g.B*r ≠ 0 ∧ g.right r ≠ r ∧ g.right r ≠ -r ∧
  g.left r*g.right r = -(g.B*r*r) ∧
  separate (g.B*r) r (g.left r) (g.right r) ≠ 0

/-- Four fixed formulae, one scalar per formula. No tuple
search: r is the sum of the same two original holes. -/
theorem permitted (z : Fin 4) (r : F) : survives (design z) r ↔ allowed z r := by
  have hl := ZMod.val_lt r
  rw [← ZMod.natCast_zmod_val r]
  generalize r.val = n at hl ⊢
  fin_cases z <;> interval_cases n <;> decide

theorem cut {z : Fin 4} (m : Duo u v h k poles) (he : (core z u v h k poles).Silent) :
    allowed z (h+k) ∧ u+v = (design z).B*(h+k) ∧
    coeff u v = (design z).left (h+k) ∧ coeff h k = (design z).right (h+k) := by
  have hp := pole_data m he
  obtain ⟨hs,ha,hd⟩ := design_only (design_spec z) hp
  refine ⟨(permitted _ _).mp ?_,hs,ha,hd⟩
  unfold survives
  rw [← hs,← ha,← hd]
  exact ⟨fun e => hp.live (by rw [e,mul_zero]),
    hp.safe.1,hp.safe.2,hp.base,separate_keys m⟩

end DuoPlate

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
