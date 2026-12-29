module

import Cyc22LiveMove
public import Cyc22SupportKernelAddress
import Cyc22PhysicalProjectiveCoordinateBasis
import Mathlib.Data.Fintype.Sum

public section

open Cyc22.LengthInterface.Boundary renaming freq_mem → in_freqZeros

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
namespace C22Incidence.SupportReadback

open Legendre.Kary.Signed.Laurent.FourierNewton
open Cyc22.LengthInterface (G coeff wave subFourier freqZeros ExactSupport Lines)
open Cyc22.LengthInterface.Erasure.Moving (fwd reflected wave_inverse wave_reverse wave_read)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
  (K readWave dim read_rank twice)

noncomputable section

private abbrev left (a : FourierTag22 → ℂ) (i : G) := a (.inl i)
private abbrev right (a : FourierTag22 → ℂ) (j : G) := a (.inr j)

private def index : Fin 22 ≃ G := Equiv.refl _

private theorem time (q : C22ProjectiveRoot) (x : C22ProjectivePoint) (i : Fin 22) :
    (c22PhysicalProjectiveDecone q).form (.inl i) x = x i := by
  erw [c22PhysicalProjective_coordinate_is_projection]; rfl

private theorem frequency (q : C22ProjectiveRoot) (x : G → ℂ) (j : G) :
    (c22PhysicalProjectiveDecone q).form (.inr j) x = fwd q.val x j := by
  change c22PhysicalForm q (.inr j) x = _
  erw [c22PhysicalForm_apply,wave_read,wave]
  apply Fintype.sum_equiv index
  intro i
  have e := (c22PhysicalProjective_coefficient q (.inr j) i).symm.trans
    (c22PhysicalProjective_fourierCoefficient q j i)
  erw [e]; rfl

/-- Exact primal zeros, including all the positions outside the zero set. -/
theorem zero_axis (q : C22ProjectiveRoot) (A V : Finset G) (w : G → ℂ) :
    (∀ m, (c22PhysicalProjectiveDecone q).form m (fwd q.val w) = 0 ↔ m ∈ marks A V) ↔
      ExactSupport w V ∧ ExactSupport (wave q.val w) Aᶜ := by
  have l (i : G) :
      ((c22PhysicalProjectiveDecone q).form (.inl i) (fwd q.val w) = 0 ↔
          Sum.inl i ∈ marks A V) ↔ (wave q.val w i ≠ 0 ↔ i ∈ Aᶜ) := by
    erw [time,wave_read,marks,Finset.inl_mem_disjSum,Finset.mem_compl]
    exact ⟨fun u => not_congr u,fun u => not_not.symm.trans ((not_congr u).trans not_not)⟩
  have r (j : G) :
      ((c22PhysicalProjectiveDecone q).form (.inr j) (fwd q.val w) = 0 ↔
          Sum.inr j ∈ marks A V) ↔ (w (-j) ≠ 0 ↔ -j ∈ V) := by
    erw [frequency,twice q.property,marks,Finset.inr_mem_disjSum,in_freqZeros]
    exact ⟨fun u => (not_congr u).trans not_not,fun u => not_not.symm.trans (not_congr u)⟩
  constructor
  · intro u
    refine ⟨fun j => ?_,fun i => (l i).mp (u _)⟩
    simpa only [neg_neg] using (r (-j)).mp (u _)
  · rintro ⟨h,g⟩ (i|j)
    · exact (l i).mpr (g i)
    · exact (r j).mpr (h (-j))

private theorem expand (x : C22ProjectivePoint) :
    (∑ i : Fin 22, x i • coordinateVector i) = x := by
  funext j
  erw [Finset.sum_apply,Finset.sum_eq_single j]
  · erw [Pi.smul_apply,smul_eq_mul,coordinateVector_same,mul_one]
  · intro i _ h
    erw [Pi.smul_apply,coordinateVector_of_ne (Ne.symm h),smul_zero]
  · simp

private theorem equation (q : C22ProjectiveRoot) (a : FourierTag22 → ℂ) (i : G) :
    (∑ m, a m • (c22PhysicalProjectiveDecone q).form m)
      (coordinateVector (A := Fin 22) i) = left a i + fwd q.val (right a) i := by
  erw [LinearMap.sum_apply,Fintype.sum_sum_type,wave_read,wave]
  apply congrArg₂ (· + ·)
  · erw [Finset.sum_eq_single (i : Fin 22)]
    · erw [LinearMap.smul_apply,time,coordinateVector_same,smul_eq_mul,mul_one]
    · intro j _ h
      erw [LinearMap.smul_apply,time,coordinateVector_of_ne h,smul_zero]
    · exact fun h => (h (Finset.mem_univ _)).elim
  · apply Fintype.sum_equiv index
    intro j
    erw [LinearMap.smul_apply,smul_eq_mul,mul_comm]
    change (c22PhysicalProjectiveDecone q).coefficient (.inr j) i * a (.inr j) = _
    erw [c22PhysicalProjective_fourierCoefficient,Nat.mul_comm]; rfl

private theorem relation_iff (q : C22ProjectiveRoot) (a : FourierTag22 → ℂ) :
    (∑ m, a m • (c22PhysicalProjectiveDecone q).form m) = 0 ↔
      right a = -reflected q.val (left a) := by
  have inv : fwd q.val (-reflected q.val (left a)) = -left a := by
    funext i
    have e := map_neg (readWave q.val i) (reflected q.val (left a))
    change fwd q.val (-reflected q.val (left a)) i =
      -fwd q.val (reflected q.val (left a)) i at e
    erw [wave_inverse q.property] at e
    exact e
  constructor
  · intro rel
    have e : fwd q.val (right a) = fwd q.val (-reflected q.val (left a)) := by
      erw [inv]
      funext i
      have h := equation q a i
      erw [rel,LinearMap.zero_apply] at h
      erw [Pi.neg_apply,eq_neg_iff_add_eq_zero,add_comm]
      exact h.symm
    have d := congrArg (reflected q.val) e
    rwa [wave_reverse q.property,wave_reverse q.property] at d
  · intro rel
    apply LinearMap.ext
    intro x
    let L := ∑ m, a m • (c22PhysicalProjectiveDecone q).form m
    change L x = 0
    erw [← expand x,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    have h := equation q a i
    erw [rel,inv,Pi.neg_apply,add_neg_cancel] at h
    have hi : L (coordinateVector i) = 0 := h
    erw [map_smul,hi,smul_zero]

private theorem active (q : C22ProjectiveRoot) (h : G → ℂ) (j : G) :
    -(reflected q.val h j) ≠ 0 ↔ wave q.val h (-j) ≠ 0 := by
  have nz : (22 : ℂ) ≠ 0 := by norm_num
  erw [neg_ne_zero,reflected,wave_read]
  exact ⟨fun ne z => ne (by erw [z,zero_div]),fun ne => div_ne_zero ne nz⟩

/-- The right coefficients of the unique extension of h are −F⁻¹h.
This is a statement on labelled relations, not a generic rank test. -/
theorem relation_axis (q : C22ProjectiveRoot) (A V : Finset G) :
    (∃ a : FourierTag22 → ℂ, (∑ m, a m • (c22PhysicalProjectiveDecone q).form m) = 0 ∧
      ∀ m, a m ≠ 0 ↔ m ∈ marks A V) ↔
    ∃ h : G → ℂ, ExactSupport h A ∧ ExactSupport (wave q.val h) Vᶜ := by
  constructor
  · rintro ⟨a,rel,s⟩
    refine ⟨left a,fun i => (s (.inl i)).trans Finset.inl_mem_disjSum,?_⟩
    intro j
    have e : right a (-j) ≠ 0 ↔ -j ∈ freqZeros V :=
      (s (.inr (-j))).trans Finset.inr_mem_disjSum
    erw [(relation_iff q a).mp rel,Pi.neg_apply,active,in_freqZeros,neg_neg] at e
    exact e.trans Finset.mem_compl.symm
  · rintro ⟨h,hs,hw⟩
    let a : FourierTag22 → ℂ := Sum.elim h (-reflected q.val h)
    refine ⟨a,(relation_iff q a).mpr rfl,?_⟩
    rintro (i|j)
    · exact (hs i).trans Finset.inl_mem_disjSum.symm
    · exact (active q h j).trans ((hw (-j)).trans
        (Finset.mem_compl.trans ((in_freqZeros V j).symm.trans Finset.inr_mem_disjSum.symm)))

end

end C22Incidence.SupportReadback
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
