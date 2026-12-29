module

public import Cyc22BandEight64NoHoleUnequalLeading
public import Cyc22BandEight64FullSignedRelation
public import Cyc22BandEight64NoHoleUnequalQuartics
public import Cyc22BandEight64NoHoleCommonQuadratic

public section

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

local notation "F₁₁" => ZMod 11

export Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
  (monic_compare)

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
  renaming linear_form → write_quotient

/-- The two gauges after taking a common column centre. No
injectivity of the eight-column function is assumed or needed. -/
theorem leading_cut (t : Fin 8 → F₁₁)
    (hz : (signedLeading t).det = 0)
    (p4 : (evenSet t).card = 4) (n4 : (oddSet t).card = 4)
    (ep : (∑ y ∈ evenSet t,y) = 0) :
    ((∑ y ∈ oddSet t,y) = 0 →
        quadraticRead (evenSet t) = quadraticRead (oddSet t)) ∧
    ((∑ y ∈ oddSet t,y) = 1 → pencilBarrier (evenSet t) (oddSet t) = 0) := by
  obtain ⟨G,D,g5,d1,hp,hn,nz⟩ := signed_pair t hz
  constructor
  · intro en
    have p := read_quartet _ p4
    have n := read_quartet _ n4
    rw [ep,map_zero,zero_mul,sub_zero] at p
    rw [en,map_zero,zero_mul,sub_zero] at n
    symm
    refine common_quadratic (evenSet t) (oddSet t)
      (quadraticRead (evenSet t)) (-(linearRead (evenSet t))) (∏ y ∈ evenSet t,y)
      (quadraticRead (oddSet t)) (linearRead (oddSet t)) (∏ y ∈ oddSet t,y)
      ?_ n p4 n4 G D g5 d1 hp hn nz
    rw [p,map_neg,neg_mul,sub_neg_eq_add]
  intro en
  have hgd : (G+D).natDegree ≤ 5 :=
    (natDegree_add_le G D).trans (max_le g5 (d1.trans (by decide)))
  obtain ⟨Q,hQ,dQ⟩ := noHoleEqualMean_factor_literal_four _ G hp g5 (by simp [p4])
  obtain ⟨R,hR,dR⟩ := noHoleEqualMean_factor_literal_four _ (G+D) hn hgd (by simp [n4])
  rw [read_quartet _ p4,ep,map_zero,zero_mul,sub_zero,write_quotient Q dQ] at hQ
  rw [read_quartet _ n4,en,map_one,one_mul,write_quotient R dR] at hR
  refine monic_compare
    (quadraticRead (evenSet t)) (linearRead (evenSet t)) (∏ y ∈ evenSet t,y)
    (quadraticRead (oddSet t)) (linearRead (oddSet t)) (∏ y ∈ oddSet t,y)
    (Q.coeff 1) (Q.coeff 0) (R.coeff 1) (R.coeff 0) D d1 ?_ ?_
  · intro hs ht hu hv
    have z : G = 0 := by simpa [hs,ht] using hQ
    exact nz z (by simpa [z,hu,hv] using hR)
  · rw [← hR,← hQ]
    ring

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
