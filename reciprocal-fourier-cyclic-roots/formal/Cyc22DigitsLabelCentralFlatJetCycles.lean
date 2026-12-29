module

public import Cyc22DigitsLabelCentralFlatJetCenter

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

/-- Three cyclic evaluations of the ordered triple. -/
abbrev pos (y z : Labels) : Labels :=
  ![dotAt y (z 0) (z 1) (z 2),dotAt y (z 1) (z 2) (z 0),dotAt y (z 2) (z 0) (z 1)]

/-- Three evaluations with the opposite cyclic orientation. -/
abbrev negs (y z : Labels) : Labels :=
  ![dotAt y (z 0) (z 2) (z 1),dotAt y (z 2) (z 1) (z 0),dotAt y (z 1) (z 0) (z 2)]

variable {y z : Labels}

theorem cycle_total (hy : total y = 0) (hz : total z = 0) :
    total (pos y z) = 0 ∧ total (negs y z) = 0 := by
  rw [plane_of_total hy,plane_of_total hz]
  simp [total,pos,negs,dotAt,plane]
  constructor <;> ring

theorem cycle_second (hy : total y = 0) (hz : total z = 0) :
    2*pw (pos y z) 2 = 3*pw y 2*pw z 2 ∧
    2*pw (negs y z) 2 = 3*pw y 2*pw z 2 := by
  rw [plane_of_total hy,plane_of_total hz]
  simp [pos,negs,pw,dotAt,plane]
  constructor <;> ring

theorem cycle_difference (hy : total y = 0) (hz : total z = 0) :
    pw (pos y z) 3 - pw (negs y z) 3 = 3*vdm y*vdm z := by
  rw [plane_of_total hy,plane_of_total hz]
  simp [pos,negs,pw,dotAt,plane,vdm]
  ring

theorem cycle_sum (hy : total y = 0) (hz : total z = 0) :
    pw (pos y z) 3 + pw (negs y z) 3 = 9*pw y 3*pw z 3 := by
  rw [plane_of_total hy,plane_of_total hz]
  simp [pos,negs,pw,dotAt,plane]
  ring

/-- Instead of a sixth-power expansion, compare two centred
triples of scalar dot products. Their quadratic sums agree. -/
structure Cycles (p n : Labels) (k a b : F) : Prop where
  left : total p = 0
  right : total n = 0
  same : pw p 2 = pw n 2
  twice : 2*pw p 2 = 3*a
  diff : pw p 3 - pw n 3 = k
  plus : pw p 3 + pw n 3 = 9*b

theorem full_cycles (y z : Labels) :
    Cycles (pos (centred y) (centred z)) (negs (centred y) (centred z))
      (3*vdm y*vdm z) (sqr y*sqr z) (cub y*cub z) := by
  obtain ⟨hp,hn⟩ := cycle_total (centre_total y) (centre_total z)
  obtain ⟨h₀,h₁⟩ := cycle_second (centre_total y) (centre_total z)
  refine ⟨hp,hn,mul_left_cancel₀ (by decide : (2:F) ≠ 0) (h₀.trans h₁.symm),?_,?_,?_⟩
  · rw [h₀,mul_assoc]
  · rw [cycle_difference (centre_total y) (centre_total z),vdm_centre,vdm_centre]
  · rw [cycle_sum (centre_total y) (centre_total z),mul_assoc]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
