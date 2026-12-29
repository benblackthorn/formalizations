module

public import Cyc22SixPowerRestore
public import Cyc22OrbitAffineRanks
public import Cyc22ActualPositiveTransformCRT

/-! Affine motion read back on the original physical CRT keys. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixPower

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {U V : Shore}

theorem motion_pair (g : C22OrbitMotion) (i : Fin 22) :
    c22ActualSiteParity (c22OrbitMoveSite g 0 i) = c22ActualSiteParity i ∧
    c22ActualSiteResidue (c22OrbitMoveSite g 0 i) =
      (g.1 : F) * c22ActualSiteResidue i + g.2 := by
  refine ⟨?_, c22OrbitMoveSite_residue g 0 i⟩
  apply Fin.ext
  have hp := (c22OrbitMoveSite_parity g 0 i).trans (add_zero _)
  have hv := congrArg ZMod.val hp
  change (((c22OrbitMoveSite g 0 i).val : ZMod 2).val) = (i.val : ZMod 2).val at hv
  change (c22OrbitMoveSite g 0 i).val % 2 = i.val % 2
  simpa only [ZMod.val_natCast] using hv

theorem unchanged_rows (U : Shore) : c22OrbitMove (1,0) 0 U = U := by
  have ht : ∀ i : Fin 22, c22OrbitEmbed (1,0) 0 i = i := by
    intro i
    change c22OrbitMoveSite (1,0) 0 i = i
    obtain ⟨hp, hr⟩ := motion_pair (1,0) i
    have he : c22ActualSiteResidue (c22OrbitMoveSite (1,0) 0 i) =
        c22ActualSiteResidue i := by simpa using hr
    exact (site_key (c22OrbitMoveSite (1,0) 0 i)).symm.trans (by rw [hp, he, site_key])
  unfold c22OrbitMove
  ext i
  rw [Finset.mem_map]
  constructor
  · rintro ⟨j, hj, he⟩
    rwa [← he, ht]
  · exact fun hi => ⟨i, hi, ht i⟩

theorem key_motion (g : C22OrbitMotion) (V : Shore) (s : Fin 2) (x : F) :
    x ∈ keys (c22OrbitMove g 0 V) s ↔
      ∃ y ∈ keys V s, (g.1 : F) * y + g.2 = x := by
  unfold keys side c22OrbitMove
  constructor
  · intro hx
    obtain ⟨i, hi, hr⟩ := Finset.mem_image.mp hx
    obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hm
    obtain ⟨hs, ht⟩ := motion_pair g j
    refine ⟨c22ActualSiteResidue j, Finset.mem_image.mpr ⟨j, ?_, rfl⟩, ht.symm.trans hr⟩
    exact Finset.mem_filter.mpr ⟨hj, hs.symm.trans hp⟩
  · rintro ⟨y, hy, he⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hm, hp⟩ := Finset.mem_filter.mp hj
    obtain ⟨hs, ht⟩ := motion_pair g j
    refine Finset.mem_image.mpr ⟨c22OrbitEmbed g 0 j, ?_, ht.trans he⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨j, hm, rfl⟩, hs.trans hp⟩

/-- Affine map with multiplier three fixing the chosen center. -/
@[expose] def wheel (z : F) : C22OrbitMotion :=
  (Units.mk0 3 (by decide), z - 3*z)

/-- Column mask acted on by the affine rotation fixing the center. -/
@[expose] def rotated (V : Shore) (z : F) := c22OrbitMove (wheel z) 0 V

theorem rank_rotated (q : C22ProjectiveRoot) (U V : Shore) (z : F) :
    (c22OrderedFourierMinor q U (rotated V z)).rank =
      (c22OrderedFourierMinor q U V).rank := by
  have h := c22OrderedFourierMinor_rank_move q (1,0) (wheel z) 0 0 U V
  rw [unchanged_rows] at h
  exact h

theorem rotated_key (V : Shore) (s : Fin 2) (z l r : F) :
    z + l * (3*r) ∈ keys (rotated V z) s ↔ z + l*r ∈ keys V s := by
  rw [rotated, key_motion]
  have hi : ((wheel z).1 : F) = (3 : F) := rfl
  have hj : (wheel z).2 = z - 3*z := rfl
  rw [hi, hj]
  have he : 3 * (z+l*r) + (z-3*z) = z + l*(3*r) := by ring
  constructor
  · rintro ⟨y, hy, ht⟩
    have h3 : (3 : F) ≠ 0 := by decide
    have hy' : y = z+l*r := mul_left_cancel₀ h3 (add_right_cancel (ht.trans he.symm))
    rwa [← hy']
  · exact fun h => ⟨_, h, he⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixPower
