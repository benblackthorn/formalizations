module

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Cyc22TwistedGram

public section

/- Transfer at an arbitrary primitive root via the one integral
   cyclotomic polynomial. No field automorphism of ℂ is assumed. -/
noncomputable section
namespace Cyc22.LengthInterface.Boundary.Gate.Root
open Polynomial

variable {z w : ℂ} {A V : Finset G}

theorem primitive_power (hz : IsPrimitiveRoot z 22) (u : Gˣ) :
    IsPrimitiveRoot (z ^ u.val.val) 22 :=
  hz.pow_of_coprime _ (ZMod.val_coe_unit_coprime u)

private theorem root (hz : IsPrimitiveRoot z 22) :
    aeval z (cyclotomic 22 ℤ) = 0 := by
  rw [aeval_def,← eval_map,map_cyclotomic]
  exact IsPrimitiveRoot.isRoot_cyclotomic (by decide) hz

theorem divides (hz : IsPrimitiveRoot z 22) (P : ℤ[X]) :
    aeval z P = 0 ↔ cyclotomic 22 ℤ ∣ P := by
  constructor
  · intro zero
    have hi : IsIntegral ℤ z := ⟨_,cyclotomic.monic 22 ℤ,root hz⟩
    rw [cyclotomic_eq_minpoly hz (by decide)]
    exact minpoly.isIntegrallyClosed_dvd hi zero
  rintro ⟨Q,rfl⟩
  rw [map_mul,root hz,zero_mul]

theorem same_clear (hz : IsPrimitiveRoot z 22) (hw : IsPrimitiveRoot w 22)
    (A V : Finset G) : Clear z A V ↔ Clear w A V := by
  rw [clear_det hz,clear_det hw]
  exact not_congr ((divides hz _).trans (divides hw _).symm)

private theorem erased (q : ℂ) (ha : A.card = 11) {i : G} (hi : i ∈ A)
    (V : Finset G) : 10 ≤ (subFourier q (A.erase i) V).rank ↔
      Clear q V (A.erase i) := by
  rw [clear_iff,swap_rank q (A.erase i) V,Finset.card_erase_of_mem hi,ha]

theorem same_safe (hz : IsPrimitiveRoot z 22) (hw : IsPrimitiveRoot w 22)
    (ha : A.card = 11) (V : Finset G) : Safe z A V ↔ Safe w A V := by
  have atSite (i : G) (hi : i ∈ A) :
      10 ≤ (subFourier z (A.erase i) V).rank ↔
      10 ≤ (subFourier w (A.erase i) V).rank :=
    (erased z ha hi V).trans ((same_clear hz hw _ _).trans (erased w ha hi V).symm)
  exact ⟨fun h i hi => (atSite i hi).mp (h i hi),
    fun h i hi => (atSite i hi).mpr (h i hi)⟩

theorem same_clean (hz : IsPrimitiveRoot z 22) (hw : IsPrimitiveRoot w 22)
    (A : Finset G) (hv : V.card = 11) : Clean z A V ↔ Clean w A V := by
  rw [clean_iff z A hv,clean_iff w A hv]
  exact same_safe hz hw hv A

theorem same_whole (hz : IsPrimitiveRoot z 22) (hw : IsPrimitiveRoot w 22)
    (ha : A.card = 11) (hv : V.card = 11) : Whole z A V ↔ Whole w A V := by
  have hc : (Aᶜ).card = 11 := by
    rw [Finset.card_compl,show Fintype.card G = 22 by decide,ha]
  rw [whole_iff hz,whole_iff hw,same_clean hz hw A hv,same_clean hz hw Vᶜ hc]

end Cyc22.LengthInterface.Boundary.Gate.Root
end
