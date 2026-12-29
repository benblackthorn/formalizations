module

public import BHT11ShiftTowerClock
public import BHT11ShiftTowerCore
public import BHT11ClockDetect
public import BHC5Rectangle
public import BHC5RationalRows

import BHT11ShiftPair
import BHC5LiteralClock
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

noncomputable section
namespace Butson.ShiftChart.Tower

variable {ℓ : ℕ} [Fact ℓ.Prime]
open Butson.PrimeClock Butson.FourierLetter
open Butson.SheetMeasure
open scoped ComplexConjugate

variable {r : ℕ} {ξ : ℂ}

/-- Tensor the prime-field block seed with the Fourier matrix on the added word coordinates. -/
abbrev actual (ξ : ℂ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ)) (r : ℕ) : TableAt ℓ r :=
  paired (p := ℓ) (r := r) (seed ξ π D) ξ

private theorem twisted (hz : IsPrimitiveRoot ξ ℓ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ)) (u : (ZMod ℓ)ˣ) (i j : SiteAt ℓ r) :
    Cyclo.twist (actual ξ π D r) u i j =
      tone ξ (u.val * (exponent π D i.1 j.1 + dot i.2 j.2)) := by
  change (tone ξ (exponent π D i.1 j.1) * wave ξ i.2 j.2) ^ u.val.val = _
  rw [wave_dot hz, ← tone_add hz, Partial.tone_pow hz, ZMod.natCast_zmod_val]

theorem entry (hz : IsPrimitiveRoot ξ ℓ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ)) (u : (ZMod ℓ)ˣ) (i j m n : SiteAt ℓ r) :
    rectangle (Cyclo.twist (actual ξ π D r) u) (i,j) (m,n) =
      ((ℓ:ℂ)^2*ℓ^r)⁻¹ *
        (seedPhase ξ π D u i.1 j.1 m.1 n.1 * tailPhase ξ u i.2 j.2 m.2 n.2) := by
  have hs : (Fintype.card (SiteAt ℓ r) : ℂ) = (ℓ:ℂ)^2*ℓ^r := by
    rw [show Fintype.card (SiteAt ℓ r) = ℓ^2 * ℓ^r from paired_order r]
    norm_num
  simp only [rectangle, Matrix.of_apply, hs, twisted hz, Partial.tone_neg hz,
    seedPhase, tailPhase, ← tone_add hz]
  apply congrArg (((ℓ:ℂ)^2*ℓ^r)⁻¹ * ·)
  apply congrArg (tone ξ)
  simp only [exponent, skew, dot_sub, dot_right]
  ring

/-- Place a three-coordinate amplitude in a single frequency mode of the physical table. -/
@[expose] def atom (ξ : ℂ) (w : KeyAt ℓ r) (z : VAt ℓ) (p : SiteAt ℓ r × SiteAt ℓ r) : ℂ :=
  tone ξ (pairK w (p.1.2,p.2.2,p.1.1.2)) * z p.1.1.1 p.2.1.1 p.2.1.2

private theorem atom_eq (hz : IsPrimitiveRoot ξ ℓ) (w : KeyAt ℓ r) (z : VAt ℓ)
    (m n : SiteAt ℓ r) :
    atom ξ w z (m,n) = (tone ξ (w.2.2*m.1.2) * z m.1.1 n.1.1 n.1.2) *
      tailMode ξ w.1 w.2.1 m.2 n.2 := by
  unfold atom tailMode pairK
  rw [tone_add hz]
  ring

private theorem split_pair {I J : Type} [Fintype I] [Fintype J]
    (f : I → I → ℂ) (g : J → J → ℂ) :
    (∑ p : (I × J) × (I × J), f p.1.1 p.2.1 * g p.1.2 p.2.2) =
    (∑ m, ∑ n, f m n) * (∑ C, ∑ B, g C B) := by
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro m _
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro C _
  rw [Finset.mul_sum]

/-- Combine the block action with the phase contributed by the two added frequency words. -/
@[expose] def imageMode (ξ : ℂ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ)) (u : (ZMod ℓ)ˣ)
    (w : KeyAt ℓ r) (z : VAt ℓ) : VAt ℓ := fun s k x =>
  tone ξ (-(FifthCount.label w.1 w.2.1 * u.inv)) * flow ξ π D u w.2.2 z s k x

/-- One character block of the actual twisted rectangle, including the
    physical normalizer 1/(ℓ^2·ℓ^r) and the common unit in all three slots. -/
theorem atom_action (hz : IsPrimitiveRoot ξ ℓ) (π : ZMod ℓ → Equiv.Perm (ZMod ℓ))
    (D : ZMod ℓ → (ZMod ℓ) → (ZMod ℓ)) (u : (ZMod ℓ)ˣ) (w : KeyAt ℓ r)
    (z : VAt ℓ) (y : SiteAt ℓ r × SiteAt ℓ r) :
    (∑ p, rectangle (Cyclo.twist (actual ξ π D r) u) y p * atom ξ w z p) =
      atom ξ w (imageMode ξ π D u w z) y := by
  obtain ⟨i,j⟩ := y
  let f : AxisAt ℓ → (AxisAt ℓ) → ℂ := fun m n =>
    seedPhase ξ π D u i.1 j.1 m n * (tone ξ (w.2.2*m.2) * z m.1 n.1 n.2)
  let g : WAt ℓ r → WAt ℓ r → ℂ := fun C B =>
    tailPhase ξ u i.2 j.2 C B * tailMode ξ w.1 w.2.1 C B
  calc
    _ = ((ℓ:ℂ)^2*ℓ^r)⁻¹ * ∑ p : SiteAt ℓ r × SiteAt ℓ r,
        f p.1.1 p.2.1 * g p.1.2 p.2.2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro p _
      obtain ⟨m,n⟩ := p
      rw [entry hz, atom_eq hz]
      dsimp only [f, g]
      ring
    _ = _ := by
      rw [split_pair f g]
      dsimp only [f, g]
      rw [core_sum hz, tail_sum hz, atom_eq hz]
      unfold imageMode
      have hl : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
      have hn : (ℓ : ℂ)^2 * ℓ^r ≠ 0 := mul_ne_zero (pow_ne_zero _ hl) (pow_ne_zero _ hl)
      apply (inv_mul_eq_iff_eq_mul₀ hn).mpr
      ring

end Butson.ShiftChart.Tower
end
