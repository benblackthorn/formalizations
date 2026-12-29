module

public import RFT31JointSound
import RFT31NinthSymmetry
import RFT31OrbitRecoding

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.JointNine

open RigidTrace NinthFibre

variable {ξ ω : ℂ} {x : Pair} {h : Time}

/-- Time lag one greater than the given index. -/
abbrev lagLabel (j : Fin 13) : Time := ((j.val + 1 : ℕ) : Time)

theorem signed_labels (h : Time) (hn : h ≠ 0) :
    ∃ j : Fin 13, h = lagLabel j ∨ h = -lagLabel j := by
  have hv : ∀ i : Fin 26, (i.val : Time) ≠ 0 →
      ∃ j : Fin 13, (i.val : Time) = lagLabel j ∨ (i.val : Time) = -lagLabel j := by
    decide
  have he := hv ⟨h.val, h.val_lt⟩
  simpa only [ZMod.natCast_zmod_val] using he (by simpa only [ZMod.natCast_zmod_val] using hn)

theorem sound (hp : halfBank x) : validAtRoots x := by
  intro ξ hξ k hk
  obtain ⟨j, hj | hj⟩ := signed_labels k hk
  · rw [hj]
    exact from_residue (hp j) hξ
  · rw [hj, negative_period _ hξ, negative_period _ hξ]
    exact from_residue (hp j) (scaled_root hξ (show IsUnit (-1 : Phase) from isUnit_one.neg))

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.JointNine
