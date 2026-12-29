module

public import BHC5BalanceTensor
public import BHC5LiteralClock

public section

/-! Orthogonality for every actual unit, including composite q.
The Fourier cancellation uses a unit times a difference, never a
division by an arbitrary nonzero residue. -/

noncomputable section
open Butson.FourierLetter
open scoped ComplexConjugate
namespace Butson.SheetMeasure.Physical
open Partial

variable {q r : ℕ} [NeZero q] {ξ ζ : ℂ}

omit [NeZero q] in
private theorem detect (u : (ZMod q)ˣ) (i k : ZMod q) :
    (u : ZMod q) * (i - k) = 0 ↔ i = k := by
  constructor
  · intro h
    have g := congrArg (fun x : ZMod q => (↑(u⁻¹) : ZMod q) * x) h
    change (↑(u⁻¹) : ZMod q) * ((u : ZMod q) * (i - k)) =
      (↑(u⁻¹) : ZMod q) * 0 at g
    rw [← mul_assoc, Units.inv_mul, one_mul, mul_zero] at g
    exact sub_eq_zero.mp g
  · rintro rfl
    rw [sub_self, mul_zero]

theorem raw_balanced (hz : IsPrimitiveRoot ξ q) (u : (ZMod q)ˣ) :
    Balanced (raw ξ u) := by
  have rows : Gram (fun i j => raw ξ u i j) := by
    intro i k
    calc
      _ = ∑ j, tone ξ ((u : ZMod q) * (i - k) * j) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        dsimp only
        rw [raw_entry hz, raw_entry hz, tone_neg hz, ← tone_add hz]
        apply congrArg (tone (q := q) ξ)
        ring
      _ = _ := by simp only [tone_sum hz, detect, ZMod.card]
  refine ⟨?_, rows, ?_⟩
  · intro i j
    rw [raw_entry hz, tone_neg hz, ← tone_add hz, add_neg_cancel, tone,
      ZMod.val_zero, pow_zero]
  · have symm (i j : ZMod q) : raw ξ u i j = raw ξ u j i := by
      rw [raw_entry hz, raw_entry hz, mul_comm i j]
    intro i k
    calc
      _ = ∑ j, raw ξ u i j * conj (raw ξ u k j) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        dsimp only
        rw [symm j i, symm j k]
      _ = _ := rows i k

end Butson.SheetMeasure.Physical
end
