module

public import RFT31RigidHistogram
import RFT31RigidPalette

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NinthFibre

open RigidTrace

variable {ξ ω : ℂ} {x y : Pair}

/-- Combined phase multiplicity of two lag differences in the rigid pair. -/
noncomputable abbrev joint (h k : Time) (d : Phase) : ℤ :=
  bins (difference (rigid false) h) (fun _ => 1) d +
  bins (difference (rigid true) k) (fun _ => 1) d

/-- Multiplicity pattern with a separate correction of minus two at zero. -/
abbrev pattern (a b : ℤ) (d : Phase) : ℤ :=
  if d.val = 0 then a - 2 else if d.val % 3 = 0 then a else b

theorem joint_sum (ξ : ℂ) (h k : Time) :
    autocorrelation (rigid false) ξ h + autocorrelation (rigid true) ξ k =
      ∑ d : Phase, (joint h k d : ℂ) * ξ ^ d.val := by
  change (∑ j : Time, ξ ^ (difference (rigid false) h j).val) +
    (∑ j : Time, ξ ^ (difference (rigid true) k j).val) = _
  rw [plain, plain, ← Finset.sum_add_distrib]
  simp only [joint, Int.cast_add, add_mul]

theorem pattern_sum (hξ : IsPrimitiveRoot ξ 9) (a b : ℤ) :
    (∑ d : Phase, (pattern a b d : ℂ) * ξ ^ d.val) = -2 := by
  rw [on_colors]
  change ((a - 2 : ℤ) : ℂ) * ξ ^ 0 + (b : ℂ) * ξ ^ 1 + (b : ℂ) * ξ ^ 2 +
    (a : ℂ) * ξ ^ 3 + (b : ℂ) * ξ ^ 4 + (b : ℂ) * ξ ^ 5 +
    (a : ℂ) * ξ ^ 6 + (b : ℂ) * ξ ^ 7 + (b : ℂ) * ξ ^ 8 = -2
  calc
    _ = ((a : ℂ) + (b : ℂ) * (ξ + ξ ^ 2)) * (1 + ξ ^ 3 + ξ ^ 6) - 2 := by
      norm_num; ring
    _ = -2 := by rw [third hξ]; ring

theorem base_lag {h : Time} {a b : ℤ} (hξ : IsPrimitiveRoot ξ 9)
    (he : ∀ d : Phase, joint h h d = pattern a b d) :
    autocorrelation (rigid false) ξ h + autocorrelation (rigid true) ξ h = -2 := by
  rw [joint_sum]
  simp only [he]
  exact pattern_sum hξ a b

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.NinthFibre
