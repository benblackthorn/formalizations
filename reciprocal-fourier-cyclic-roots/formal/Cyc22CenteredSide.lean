module

public import Cyc22CenteredDeterminant
public import Cyc22BalancedSites
public import Cyc22SevenLayers

/-!
# The signed cofactors as a signal on a specified original row layer
-/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
  renaming mount → band

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.Centered

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open SevenOne.Balanced

/-- No collision at the last coefficient. No test is made on Fourier data. -/
abbrev OnRows (p : Frame) (T : Finset F) : Prop :=
  p.i ∈ T ∧ p.j ∈ T ∧ p.k ∈ T ∧ p.m ∈ T ∧
  p.m ≠ p.i ∧ p.m ≠ p.j ∧ p.m ≠ p.k

/-- Place a coefficient at the original residue and undo the column shift. -/
@[expose] noncomputable def point (q : C22ProjectiveRoot) (y k z r : F)
    (c : ℂ) : Signal :=
  fun x => if x = y+k*r then capWave q (-(k*r*z)) * c else 0

/-- Scale all four cofactors by the same scalar w on this parity layer. -/
@[expose] noncomputable def side (q : C22ProjectiveRoot) (p : Frame)
    (y k z l : F) (w : ℂ) : Signal :=
  point q y k z p.i (w * coI q (k*l) p) +
  point q y k z p.j (w * coJ q (k*l) p) +
  point q y k z p.k (w * coK q (k*l) p) +
  point q y k z p.m (w * coM q (k*l) p)

theorem side_within (q : C22ProjectiveRoot) {p : Frame} {T : Finset F}
    (h : OnRows p T) (y k z l : F) (w : ℂ) :
    Within (band y k T) (side q p y k z l w) := by
  obtain ⟨hi,hj,hk,hm,_⟩ := h
  intro x hx
  by_contra hout
  have off (r : F) (hr : r ∈ T) (c : ℂ) : point q y k z r c x = 0 := by
    have hn : x ≠ y+k*r := by
      intro he
      exact hout (band_mem.mpr ⟨r,hr,he.symm⟩)
    rw [point, ite_eq_right hn]
  apply hx
  simp only [side, Pi.add_apply, off _ hi, off _ hj, off _ hk, off _ hm, zero_add]

theorem side_ne (q : C22ProjectiveRoot) {p : Frame} {T : Finset F}
    (h : OnRows p T) (y k z l : F) (hk : k ≠ 0)
    (hc : coM q (k*l) p ≠ 0) : side q p y k z l 1 ≠ 0 := by
  obtain ⟨_,_,_,_,hi,hj,hm⟩ := h
  have off (r : F) (hr : p.m ≠ r) : y+k*p.m ≠ y+k*r :=
    fun he => hr (affine_inj y hk he)
  intro he
  have atM := congrFun he (y+k*p.m)
  simp only [side, Pi.add_apply, point, ite_eq_right (off _ hi), ite_eq_right (off _ hj),
    ite_eq_right (off _ hm), ite_true, zero_add, one_mul, Pi.zero_apply] at atM
  exact (mul_ne_zero (capWave_ne q _) hc) atM

private theorem point_sum (q : C22ProjectiveRoot) (y k z l r d : F) (c : ℂ) :
    layerPrice q (point q y k z r c) (z+l*d) =
      capWave q (y*(z+l*d)) * (c * turn q (k*l) r d) := by
  rw [layerPrice, Finset.sum_eq_single (y+k*r)]
  · rw [point, ite_eq_left rfl, turn]
    calc
      _ = c * (capWave q (-(k*r*z)) * capWave q ((z+l*d)*(y+k*r))) := by ring
      _ = c * (capWave q (y*(z+l*d)) * capWave q ((k*l)*(r*d))) := by
        rw [← capWave_add, ← capWave_add,
          show -(k*r*z)+(z+l*d)*(y+k*r) = y*(z+l*d)+(k*l)*(r*d) by ring]
      _ = _ := by ring
  · intro x _ hx
    rw [point, ite_eq_right hx, zero_mul]
  · simp

private theorem add_sum (q : C22ProjectiveRoot) (P Q : Signal) (t : F) :
    layerPrice q (P+Q) t = layerPrice q P t + layerPrice q Q t := by
  simp only [layerPrice, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem side_price (q : C22ProjectiveRoot) (p : Frame) (y k z l d : F) (w : ℂ) :
    layerPrice q (side q p y k z l w) (z+l*d) =
      capWave q (y*(z+l*d)) * (w * chord q (k*l) p d) := by
  simp only [side, add_sum, point_sum, expansion]
  ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.Centered
end
