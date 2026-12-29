module

public import Cyc22PaleyBandSevenSingleIsolate
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

open Polynomial IntegralJet

variable {K H : Keys}

/-- Bounded position obtained from the enumeration of the selected sites. -/
@[expose] def lowIndex (hh : H.card = 4) (t : ↥H) : Fin 5 :=
  ⟨(H.equivFin t).val,by have h := (H.equivFin t).isLt; omega⟩

theorem lowIndex_hits (hh : H.card = 4) {j : ℕ} (hj : j < 4) :
    ∃ i, (lowIndex hh i).val = j := by
  let v : Fin H.card := ⟨j,by omega⟩
  refine ⟨H.equivFin.symm v,?_⟩
  simp only [lowIndex,Equiv.apply_symm_apply,v]

theorem unit_power (j : ℕ) : (unitFactor^j).coeff 0 = 1 := by
  change constantCoeff (unitFactor^j) = 1
  rw [map_pow]
  change (unitFactor.coeff 0)^j = 1
  rw [unitFactor_zero,one_pow]

theorem unscale_moment (u : IntegralDual K) {j : ℕ} (hj : j < K.card)
    (w : ↥H → F) (he : (∑ t : ↥H, atInt (0 : F) (row u j t.val) * w t) = 0) :
    (∑ t : ↥H, t.val^j*w t) = 0 := by
  simp only [← row_origin u hj,normalRow,prepared,mul_coeff_zero,
    unit_power,one_mul,at_origin parameter_divisible]
  simp only [mul_assoc,← Finset.mul_sum,he,mul_zero]

theorem four_low (u : IntegralDual K) (hk : K.card = 5)
    (hh : H.card = 4) (N : Keys) : (table u H N).solitary (lowIndex hh) := by
  intro w hw
  refine isolate hh w ?_
  intro j hj
  obtain ⟨i,hi⟩ := lowIndex_hits hh hj
  have he := hw i
  change (∑ t : ↥H, atInt (0 : F) (row u (lowIndex hh i).val t.val) * w t) = 0 at he
  rw [hi] at he
  exact unscale_moment u (by omega) w he

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
