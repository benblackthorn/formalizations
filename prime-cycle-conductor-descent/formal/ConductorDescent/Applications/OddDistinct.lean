module

public import ConductorDescent.Applications.OddSupply
import Mathlib.Algebra.Field.ZMod

/-!
# Distinctness of the affine images

The centre recovers the translation. Minimum scores distinguish
different proposed masks. Within one orbit the first return
test distinguishes all retained powers of two.
-/

public section

namespace ConductorDescent.OddCatalog

/-- Apply the translation after the dilation. -/
@[expose]
def moved (x : ((_ : ℕ) × ℕ) × ZMod 29) : Finset (ZMod 29) := pull 1 x.2 (base x.1)

variable {r s : (_ : ℕ) × ℕ}

theorem power_ne (k : ℕ) : (2 : ZMod 29) ^ k ≠ 0 := by
  have h : (2 : ZMod 29) ≠ 0 := by decide
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  exact pow_ne_zero _ h

theorem base_allowed (hr : r ∈ slots) : Allowed (base r) := by
  unfold Allowed base
  rw [pull_card (power_ne _)]
  exact permitted (slot_bounds hr).2

private theorem base_centred (hr : r ∈ slots) : ∑ x ∈ base r, x = 0 := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  have he := pull_sum (power_ne r.1) 0 (sites r.2)
  rw [centred (slot_bounds hr).2, mul_zero, add_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (power_ne _)

private theorem same_orbit (hs : s ∈ slots) (he : base r = base s) :
    s.2 ≤ r.2 := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  have hj := (slot_bounds hs).2
  have ha := congrArg (pull ((2 : ZMod 29) ^ r.1)⁻¹ 0) he
  unfold base at ha
  simp only [pull_twice, mul_zero, zero_add, mul_inv_cancel₀ (power_ne _), pull_id] at ha
  have hm := minimum_score hj
    (mul_ne_zero (power_ne s.1) (inv_ne_zero (power_ne r.1))) (sign r.2)
  rw [← ha] at hm
  exact le_of_not_gt fun h => (sorted h hj).not_ge hm

private theorem same_step (hs : s ∈ slots) (he : base r = base s) (hi : r.2 = s.2) :
    s.1 ≤ r.1 := by
  have : Fact (Nat.Prime 29) := ⟨by decide⟩
  by_contra! hn
  apply no_return hs (k := s.1 - r.1) (by omega) (by omega)
  have hh := congrArg (pull ((2 : ZMod 29) ^ r.1)⁻¹ 0) he
  unfold base at hh
  simp only [pull_twice, mul_zero, zero_add, mul_inv_cancel₀ (power_ne _), pull_id, hi] at hh
  have ht : (2 : ZMod 29) ≠ 0 := by simpa using power_ne 1
  rw [pow_sub₀ _ ht hn.le]
  exact hh.symm

private theorem base_equal (hr : r ∈ slots) (hs : s ∈ slots) (he : base r = base s) : r = s := by
  have hi := le_antisymm (same_orbit hr he.symm) (same_orbit hs he)
  have hj := le_antisymm (same_step hr he.symm hi.symm) (same_step hs he hi)
  exact Sigma.ext hj (heq_of_eq hi)

theorem different {x y : ((_ : ℕ) × ℕ) × ZMod 29} (hr : x.1 ∈ slots) (hs : y.1 ∈ slots)
    (he : moved x = moved y) : x = y := by
  have hu : (1 : ZMod 29) ≠ 0 := by decide
  have hg := congrArg (pull 1 (-y.2)) he
  unfold moved at hg
  simp only [pull_twice, one_mul, neg_add_cancel, pull_id] at hg
  have hb := pull_origin (base_allowed hr) hu (base_centred hr) (base_centred hs) hg
  rw [hb, pull_id] at hg
  rw [neg_add_eq_zero] at hb
  exact Prod.ext (base_equal hr hs hg) hb.symm

end ConductorDescent.OddCatalog
