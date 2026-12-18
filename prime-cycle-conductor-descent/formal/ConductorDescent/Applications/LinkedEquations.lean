module

public import ConductorDescent.Applications.SkewTests
public import ConductorDescent.Applications.SplitMasks
import Mathlib.Tactic.Abel

/-!
# The four-against-fourteen frame

Align the two masks at digit one by a translated reflection of the
second row. The remaining masks at digit two may be different. Their
difference has zero skew with the common mask. The carry determines
the autocorrelation of the ten-site complement on the second row.
-/

public section

namespace ConductorDescent

variable {u v : ResidueWord} {s : CyclicTime 29}

theorem missing_four (h : occupiedResidues u = {0, 1, 2, 3}) (x : CyclicTime 29) :
    u x ≠ 4 := by
  intro he
  have hm : (4 : ZMod 5) ∈ occupiedResidues u := Finset.mem_image.mpr ⟨x, Finset.mem_univ _, he⟩
  rw [h] at hm
  exact (by decide : (4 : ZMod 5) ∉ ({0, 1, 2, 3} : Finset (ZMod 5))) hm

theorem align_masks
    (ha : (residueMask u 1).image (fun j => s * j⁻¹) = residueMask v 1) :
    reflected s (mask v 1) = mask u 1 := by
  funext x
  have hi (y : CyclicTime 29) : s * y⁻¹ = s * x⁻¹ ↔ y = x := by simp
  have hx : v (s * x⁻¹) = 1 ↔ u x = 1 := by
    have hh := Finset.ext_iff.mp ha (s * x⁻¹)
    simpa only [residueMask, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, hi, exists_eq_right] using hh.symm
  simp only [reflected, mask, hx]

private theorem lower_sum {a : ℕ} (h₀ : (residueMask u 0).card = a)
    (h₁ : (residueMask u 1).card = 5) :
    ∑ x, lowerMask u x = (a : ZMod 5) := by
  simp only [lowerMask, Pi.add_apply, Finset.sum_add_distrib, sum_mask]
  rw [residueMask] at h₀ h₁
  rw [h₀, h₁, ZMod.natCast_self, add_zero]

/-- The skew and norm equations in aligned coordinates. The mask at two
on the second row is reflected before subtracting it from the first. -/
@[expose]
def LinkedEquations (u v : ResidueWord) (s : CyclicTime 29) : Prop :=
  let A := mask u 1
  let X := mask u 2
  let Z := reflected s (mask v 2)
  let B := reflected s (1 - lowerMask v)
  ∀ t, skew A (X - Z) t = 0 ∧
    cross B B t = 9 - cross (lowerMask u) (lowerMask u) t - cross A X t - cross Z A t

/-- The tests on low words imply both aligned equations, with no assumption
on the two masks at digit two. -/
theorem linked_equations (h : LiftTests u v) (hu : occupiedResidues u = {0, 1, 2, 3})
    (hv : occupiedResidues v = {0, 1, 2, 3})
    (hu₀ : (residueMask u 0).card = 4) (hv₀ : (residueMask v 0).card = 14)
    (hu₁ : (residueMask u 1).card = 5) (hv₁ : (residueMask v 1).card = 5)
    (ha : (residueMask u 1).image (fun j => s * j⁻¹) = residueMask v 1) :
    LinkedEquations u v s := by
  have hm := align_masks ha
  have hcv (t : CyclicTime 29) :
      cross (reflected s (mask v 2)) (mask u 1) t = cross (mask v 1) (mask v 2) t := by
    rw [← hm, cross_reflected]
  intro t
  constructor
  · rw [skew_sub_right, ← hm, skew, skew, cross_reflected, cross_reflected, hm,
      sub_sub_eq_add_sub]
    have hi := h.lags.inner (missing_four hu) (missing_four hv) t
    unfold skew at hi
    exact Eq.trans (by abel) hi
  · rw [cross_reflected, cross_complement, lower_sum hv₀ hv₁, hcv]
    have hc := h.mask_equation (missing_four hu) (missing_four hv) t
    rw [lower_sum hu₀ hu₁, lower_sum hv₀ hv₁] at hc
    have he : (Fintype.card (CyclicTime 29) : ZMod 5) -
        (↑(14 : ℕ) + ↑(14 : ℕ)) = 9 - (↑(4 : ℕ) + ↑(14 : ℕ)) := by
      simp only [CyclicTime, Fintype.card_multiplicative, ZMod.card]
      decide
    rw [he, ← hc]
    abel

end ConductorDescent
