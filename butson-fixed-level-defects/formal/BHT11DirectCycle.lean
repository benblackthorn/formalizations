module

public import BHT11DirectSpike

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

noncomputable section
namespace BHT11Direct

variable {q : ℕ}

/-- Invariant line with intercept `ℓ` and slope `a/b` in the base residue coordinates. -/
@[expose] def line (a b : (ZMod q)ˣ) (ℓ s : ZMod q) : ZMod q :=
  ℓ + (a : ZMod q) * (↑(b⁻¹) : ZMod q) * s

theorem line_step (a b u : (ZMod q)ˣ) (ℓ s : ZMod q) :
    line a b ℓ (s+jump b u) = line a b ℓ s + jump a u := by
  have cancel : (↑(b⁻¹) : ZMod q) * (b : ZMod q) = 1 := by simp
  calc
    _ = line a b ℓ s + jump a u * ((↑(b⁻¹) : ZMod q) * (b : ZMod q)) := by
      unfold line jump
      ring
    _ = _ := by rw [cancel, mul_one]

/-- Parametrize a line from `s` by consecutive steps of length `b/u`. -/
@[expose] def patrol (b u : (ZMod q)ˣ) (s : ZMod q) : Equiv.Perm (ZMod q) where
  toFun t := s + jump b u * t
  invFun x := jump u b * (x-s)
  left_inv t := by
    change jump u b * (s + jump b u * t - s) = t
    have m : jump u b * jump b u = 1 := by
      calc
        _ = ((u : ZMod q) * (↑(u⁻¹) : ZMod q)) *
            ((b : ZMod q) * (↑(b⁻¹) : ZMod q)) := by unfold jump; ring
        _ = 1 := by simp
    rw [show s + jump b u * t - s = jump b u * t by ring, ← mul_assoc, m, one_mul]
  right_inv x := by
    change s + jump b u * (jump u b * (x-s)) = x
    have m : jump b u * jump u b = 1 := by
      calc
        _ = ((b : ZMod q) * (↑(b⁻¹) : ZMod q)) *
            ((u : ZMod q) * (↑(u⁻¹) : ZMod q)) := by unfold jump; ring
        _ = 1 := by simp
    rw [← mul_assoc, m, one_mul]
    ring

theorem patrol_step (b u : (ZMod q)ˣ) (s t : ZMod q) :
    patrol b u s (t+1) = patrol b u s t + jump b u := by
  change s + jump b u * (t+1) = s + jump b u * t + jump b u
  ring

variable [NeZero q]

private theorem at_zero (K : ZMod q → ZMod q) :
    (∑ s, spike s (K s)) = hit (K 0) := by
  rw [Finset.sum_eq_single (0 : ZMod q)]
  · simp [spike]
  · intro s _ ne
    simp [spike,ne]
  · simp

private theorem at_move (B : ZMod q) (K : ZMod q → ZMod q) :
    (∑ s, spike (s+B) (K s)) = hit (K (-B)) := by
  rw [Finset.sum_eq_single (-B)]
  · simp [spike]
  · intro s _ ne
    have nz : s+B ≠ 0 := by
      intro h
      apply ne
      calc
        _ = s+B-B := by ring
        _ = _ := by rw [h]; ring
    simp [spike,nz]
  · simp

theorem line_sum (a b u : (ZMod q)ˣ) (ℓ : ZMod q) :
    (∑ s : ZMod q, edge a b u s (line a b ℓ s)) =
      (u : ZMod q) * (hit (ℓ+jump a u) - 2 * hit ℓ + hit (ℓ-jump a u)) := by
  have z : line a b ℓ 0 = ℓ := by simp [line]
  have m : line a b ℓ (-jump b u) = ℓ - jump a u := by
    have eq := line_step a b u ℓ (-jump b u)
    rw [neg_add_cancel, z] at eq
    calc
      _ = line a b ℓ (-jump b u) + jump a u - jump a u := by ring
      _ = _ := by rw [← eq]
  unfold edge
  rw [← Finset.mul_sum]
  simp only [Finset.sum_sub_distrib]
  rw [at_zero (fun s => line a b ℓ s + jump a u),
    at_move (jump b u) (fun s => line a b ℓ s + jump a u),
    at_zero (line a b ℓ), at_move (jump b u) (line a b ℓ)]
  rw [z, m, sub_add_cancel]
  ring

/-- Sum of the actual forward-step exponents over all q time labels,
    starting at any s on the line. -/
theorem period (a b u : (ZMod q)ˣ) (ℓ s : ZMod q) :
    (∑ t : ZMod q, edge a b u (patrol b u s t) (line a b ℓ (patrol b u s t))) =
      (u : ZMod q) * (hit (ℓ+jump a u) - 2 * hit ℓ + hit (ℓ-jump a u)) :=
  (Equiv.sum_comp (patrol b u s) (fun x => edge a b u x (line a b ℓ x))).trans
    (line_sum a b u ℓ)

end BHT11Direct
