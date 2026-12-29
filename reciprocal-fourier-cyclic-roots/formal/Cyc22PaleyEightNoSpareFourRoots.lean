module

public import Cyc22PaleyEightNoSpareFourWaveRead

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

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace FourCut

/-- Fifth roots including the point deleted on the odd row. -/
abbrev orbitKeys : Keys := insert 1 rightSet

theorem orbit_mem (x : F) : x ∈ orbitKeys ↔ x^5 = 1 := by
  rw [orbitKeys,Finset.mem_insert,right_poly]
  have e : (x-1)*cut4 (-1) 1 1 1 x = x^5-1 := by
    unfold cut4
    ring
  calc
    _ ↔ (x-1)*cut4 (-1) 1 1 1 x = 0 := by rw [mul_eq_zero,sub_eq_zero]
    _ ↔ _ := by rw [e,sub_eq_zero]

theorem translate_orbit {a : F} (ha : a^5 = 1) :
    orbitKeys.image (fun t => a*t) = orbitKeys := by
  have n : a ≠ 0 := by
    intro v
    rw [v] at ha
    exact (show (0:F)^5 ≠ 1 by decide) ha
  ext x
  rw [Finset.mem_image,orbit_mem]
  constructor
  · rintro ⟨y,h,rfl⟩
    rw [mul_pow,ha,(orbit_mem y).mp h,one_mul]
  intro e
  refine ⟨x/a,(orbit_mem _).mpr ?_,mul_div_cancel₀ _ n⟩
  rw [div_pow,e,ha,div_one]

theorem same_orbit (q : C22ProjectiveRoot) {u v : F} (a : u ≠ 0)
    (p : u^5 = v^5) :
    (∑ x ∈ orbitKeys, capWave q (u*x)) =
      ∑ x ∈ orbitKeys, capWave q (v*x) := by
  have h : (v/u)^5 = 1 := by rw [div_pow,← p,div_self (pow_ne_zero _ a)]
  have k : v/u ≠ 0 := by
    intro e
    rw [e] at h
    exact (show (0:F)^5 ≠ 1 by decide) h
  have g : Function.Injective (fun x => (v/u)*x) := by
    intro i j l
    exact mul_left_cancel₀ k l
  calc
    _ = ∑ x ∈ orbitKeys.image (fun t => (v/u)*t), capWave q (u*x) := by
          rw [translate_orbit h]
    _ = _ := by
          rw [Finset.sum_image g.injOn]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← mul_assoc,mul_div_cancel₀ _ a]

theorem matched_orbit (q : C22ProjectiveRoot) {d k : F}
    (a : d+k ≠ 0) (p : (d+k)^5 = (d-k)^5) :
    (∑ x ∈ rightSet, sine q (k*x) * capWave q (d*x)) =
      -(sine q k * capWave q d) := by
  have z : (∑ x ∈ orbitKeys, sine q (k*x)*capWave q (d*x)) = 0 := by
    have u (x : F) : sine q (k*x)*capWave q (d*x) =
        capWave q ((d+k)*x)-capWave q ((d-k)*x) := by
      rw [sine,sub_mul,← capWave_add,← capWave_add,
        show k*x+d*x=(d+k)*x by ring,show -(k*x)+d*x=(d-k)*x by ring]
    simp only [u,Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (same_orbit q a p)
  rw [orbitKeys,Finset.sum_insert (by decide : (1:F) ∉ rightSet),
    mul_one,mul_one] at z
  linear_combination z

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
