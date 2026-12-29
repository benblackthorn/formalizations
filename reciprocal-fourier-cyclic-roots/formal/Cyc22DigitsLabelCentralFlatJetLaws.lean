module

public import Cyc22DigitsLabelCentralFlatJetCycles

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

variable {p n : Labels} {k a b : F}

theorem Cycles.four (h : Cycles p n k a b) : pw p 4 - pw n 4 = 0 := by
  apply mul_left_cancel₀ (by decide : (2 : F) ≠ 0)
  rw [mul_sub,(newton_plane h.left).1,(newton_plane h.right).1,h.same,sub_self,mul_zero]

theorem Cycles.five (h : Cycles p n k a b) : 4*(pw p 5 - pw n 5) = 5*k*a := by
  have he : 6*(pw p 5 - pw n 5) = 5 * pw p 2 * k := by
    rw [mul_sub,(newton_plane h.left).2.1,(newton_plane h.right).2.1,← h.same,
      ← mul_sub,h.diff]
  apply mul_left_cancel₀ (by decide : (3 : F) ≠ 0)
  calc
    _ = 2*(6*(pw p 5 - pw n 5)) := by ring
    _ = 5*k*(2*pw p 2) := by rw [he]; ring
    _ = _ := by rw [h.twice]; ring

theorem Cycles.six (h : Cycles p n k a b) : pw p 6 - pw n 6 = 3*k*b := by
  apply mul_left_cancel₀ (by decide : (12 : F) ≠ 0)
  calc
    _ = 4 * (pw p 3 - pw n 3) * (pw p 3 + pw n 3) := by
      rw [mul_sub,(newton_plane h.left).2.2,(newton_plane h.right).2.2,h.same]
      ring
    _ = _ := by rw [h.diff,h.plus]; ring

/-- Triple translated coordinatewise by a common residue. -/
abbrev slid (p : Labels) (r : F) : Labels := fun i => p i + r

private theorem drift_dot (y : Labels) (a b c r : F) (hr : a + b + c = 3*r) :
    dotAt y a b c =
      dotAt (centred y) (a-r) (b-r) (c-r) + 3*mean y*r := by
  have he := mean_read y
  unfold total at he
  calc
    _ = dotAt (centred y) (a-r) (b-r) (c-r) + 3*mean y*r +
        (a+b+c-3*r)*mean y + (y 0+y 1+y 2-3*mean y)*r := by
      unfold dotAt centred
      ring
    _ = _ := by rw [hr,he,sub_self,sub_self,zero_mul,zero_mul,add_zero,add_zero]

theorem slide_pos (y z : Labels) :
    pos y z = slid (pos (centred y) (centred z)) (phase y z) := by
  have h : z 0 + z 1 + z 2 = 3*mean z := (mean_read z).symm
  funext i
  fin_cases i <;> simp [pos,slid,phase,centred]
  · exact drift_dot y _ _ _ _ h
  · exact drift_dot y _ _ _ _ (by rw [← h]; ring)
  · exact drift_dot y _ _ _ _ (by rw [← h]; ring)

theorem slide_negs (y z : Labels) :
    negs y z = slid (negs (centred y) (centred z)) (phase y z) := by
  have h : z 0 + z 1 + z 2 = 3*mean z := (mean_read z).symm
  funext i
  fin_cases i <;> simp [negs,slid,phase,centred] <;>
    exact drift_dot y _ _ _ _ (by rw [← h]; ring)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
