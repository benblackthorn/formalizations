module

public import RFT31FurtherStatement
public import RFT31CircleOffset
public import RFT31CircleOrder
public import RFT31NormalizeLaw

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Further

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open CongruenceTorus.Indexed ShortWindow Finite29.Dephase

variable {P : Raw} {t ω ν : ℂ}

theorem narrowAt (hp : samples P) (b : Bool) : narrow 0 2 (chart P b) :=
  reindex ⟨period_pos 0,hp.1 b⟩ (hp.2.1 b)

theorem unitAt (hp : samples P) (ht : ‖t‖ = 1) (b : Bool) :
    unitRow (plain P b t) := by
  intro j
  have hc := Complex.norm_eq_one_of_pow_eq_one (hp.1 b j) (by decide)
  change ‖P.color b j * t ^ (chart P b).height j‖ = 1
  rw [norm_mul, norm_pow, hc, ht, one_pow, one_mul]

theorem rephased (hp : samples P) (ht : t ≠ 0) (b : Bool) :
    source P t b = fixedZero (plain P b t) := by
  funext j
  change original (P.color b) (P.height b) t j / original (P.color b) (P.height b) t 0 = _
  rw [read_entry (hp.2.1 b) ht j, read_entry (hp.2.1 b) ht 0]
  exact mul_div_mul_left _ _ (offset_nonzero ht (P.base b))

theorem sampleTest (hp : samples P) : tested 0 (chart P false) (chart P true) := by
  intro z hz
  have hn : z ≠ 0 := normNe (Complex.norm_eq_one_of_pow_eq_one hz (period_pos 0).ne')
  exact (read_pair (hp.2.1 false) (hp.2.1 true) hn).mp (hp.2.2 z hz)

theorem root26 : IsPrimitiveRoot (point 26) 26 :=
  Complex.isPrimitiveRoot_exp 26 (by decide)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Further
