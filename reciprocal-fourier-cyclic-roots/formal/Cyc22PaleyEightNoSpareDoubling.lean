module

public import Cyc22PaleyEightNoSparePriceCongruence

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

variable {q : C22ProjectiveRoot} {x y : ℂ}

theorem Coupled.symm (h : Coupled q x y) : Coupled q y x := by
  obtain ⟨a,ha,ea⟩ := h.gap
  exact ⟨h.right,h.left,-a,by simpa using ha.neg,by linear_combination -ea⟩

theorem scale_odd {x : ℂ} (h : IntegralAt q x 0) : Coupled q (11*x) x := by
  have k : IntegralAt q 11 11 := by simpa using integral_int q 11
  have t : IntegralAt q 5 5 := by simpa using integral_int q 5
  exact ⟨⟨_,k.mul h⟩,⟨_,h⟩,5*x,t.massTrail h,by ring⟩

theorem frobenius_six {a b c d e f : ℂ}
    (ha : IntegralAt q a 1) (hb : IntegralAt q b 1) (hc : IntegralAt q c 1)
    (hd : IntegralAt q d 1) (he : IntegralAt q e 1) (hf : IntegralAt q f 1) :
    Coupled q ((a+b+c-(d+e+f))^2)
      (a*a+b*b+c*c-(d*d+e*e+f*f)) := by
  have p := (ha.add hb).add hc
  have n := (hd.add he).add hf
  have t := p.sub n
  have u := ((ha.mul ha).add (hb.mul hb)).add (hc.mul hc)
  have v := ((hd.mul hd).add (he.mul he)).add (hf.mul hf)
  have m := (ha.mul hb).add ((ha.add hb).mul hc)
  have r := (hd.mul he).add ((hd.add he).mul hf)
  refine ⟨⟨0,by rw [pow_two]; exact t.mul t⟩,⟨_,u.sub v⟩,
    a*b+(a+b)*c+(d*e+(d+e)*f)+(d*d+e*e+f*f)-(a+b+c)*(d+e+f),?_,by ring⟩
  exact ((m.add r).add v).sub (p.mul n)

/-- Coordinatewise doubling of a site vector. -/
abbrev doubleSites
    (u : CentralFold.TripleJets.Labels) : CentralFold.TripleJets.Labels := fun i => u i + u i

theorem twice_clean {u : CentralFold.TripleJets.Labels} (h : Clean u) : Clean (doubleSites u) := by
  have hn {a b : F} (e : a ≠ b) : a+a ≠ b+b := by
    intro w
    rw [← two_mul,← two_mul] at w
    exact e (mul_left_cancel₀ (by decide : (2:F) ≠ 0) w)
  exact ⟨hn h.1,hn h.2.1,hn h.2.2⟩

theorem twice_minor (q : C22ProjectiveRoot) (u : CentralFold.TripleJets.Labels) (a b c : F) :
    Coupled q ((minor q u a b c)^2) (minor q (doubleSites u) a b c) := by
  have e (x y z : F) :
      dotAt (doubleSites u) x y z = dotAt u x y z + dotAt u x y z := by
    unfold dotAt doubleSites
    ring
  have step (x y z : F) : capWave q (dotAt (doubleSites u) x y z) =
      capWave q (dotAt u x y z) * capWave q (dotAt u x y z) := by rw [e,capWave_add]
  simp only [minor,priceAt,orbit_at,one_mul,step]
  exact frobenius_six (integral_wave _ _) (integral_wave _ _) (integral_wave _ _)
    (integral_wave _ _) (integral_wave _ _) (integral_wave _ _)

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
