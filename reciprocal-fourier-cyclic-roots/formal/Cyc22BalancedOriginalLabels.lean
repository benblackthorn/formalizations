module

import Cyc22DigitsLabelCentralFlatPlace
public import Cyc22BalancedColumnFactors

/-!
# Undo the row translation, ordered signs and reciprocal frequency scaling
-/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
  renaming mount → band

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open SevenOne.Balanced

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold
  renaming keys_ext → same_masks

private theorem with_origin (y k a : F) :
    band y k (insert 0 (band 0 a tri)) = band y (k*a) base := by
  have e : insert 0 (band 0 a tri) = band 0 a base := by
    rw [base,band,band,Finset.image_insert,mul_zero,add_zero]
  rw [e,combine,mul_zero,add_zero]

variable {P : Panel} {U V : Shore} {y k z : F} {ε : Fin 2}

theorem Labels.rows_exact (marks : Labels U V P y k z ε) (o : Opposite P 0) :
    U = rows y k := by
  apply same_masks
  · rw [marks.even,o.even,with_origin,mul_one,rows,join_even]
  · rw [marks.odd,o.odd,with_origin,mul_neg_one,rows,join_odd]

/-- The physical column scale is s/k. The original ε is retained, even if
the three-site layer is the even one. -/
theorem Labels.cols_exact (marks : Labels U V P y k z ε) {s : F}
    (hc : P.C = band 0 s wide) (hd : P.D = band 0 s tri) :
    V = cols z (k⁻¹*s) ε := by
  have hi := marks.large
  have hj := marks.small
  rw [hc,combine,mul_zero,add_zero] at hi
  rw [hd,combine,mul_zero,add_zero] at hj
  by_cases h : ε = 0
  · rw [largeKeys,ite_eq_left h] at hi
    rw [smallKeys,ite_eq_left h] at hj
    rw [cols,ite_eq_left h]
    apply same_masks
    · rw [hi,join_even]
    · rw [hj,join_odd]
  · rw [largeKeys,ite_eq_right h] at hi
    rw [smallKeys,ite_eq_right h] at hj
    rw [cols,ite_eq_right h]
    apply same_masks
    · rw [hj,join_even]
    · rw [hi,join_odd]

theorem labelled {q : C22ProjectiveRoot} (p : (U,V) ∈ balancedOne q) :
    ∃ y k z l : F, ∃ ε : Fin 2, k ≠ 0 ∧ l ≠ 0 ∧ U = rows y k ∧ V = cols z l ε := by
  obtain ⟨y,k,z,ε,P,h,t,hk,marks,s,o,u⟩ := centered_panel p
  have g : Located P h := ⟨s,o⟩
  obtain ⟨a,ha,hc,hd⟩ := g.columns u
  exact ⟨y,k,z,k⁻¹*a,ε,hk,mul_ne_zero (inv_ne_zero hk) ha,
    marks.rows_exact o,marks.cols_exact hc hd⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
