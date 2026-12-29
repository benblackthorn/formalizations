module

public import RFT31HalfMoment
public import RFT31GraphDual

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

open CongruenceTorus AnchorSlot

variable {u t v ω : ℂ} {m r p : ℕ} {f : ℂ → ℂ}
variable {c : ZMod 5 → ℂ} {i : Fin 29} {b : Bool}

variable {D K e : ℂ}

/-- Five coefficients with a correction at degree two. -/
noncomputable abbrev fifth (c : ZMod 5 → ℂ) (D K e : ℂ) (j : ZMod 5) : ℂ :=
  D * (e^j.val * c j) + if j = 2 then e^2 * (D-K) else 0

theorem evaluate (hc : represents f c) (he : e ≠ 0)
    (hv : IsPrimitiveRoot v 5) (D K : ℂ) (l : ZMod 5) :
    transform v (fifth c D K e) l =
      (e * v^l.val)^2 * (D * (f (e * v^l.val) + 1) - K) := by
  let w := v^l.val
  have hn : w ≠ 0 := pow_ne_zero _ (hv.ne_zero (by decide))
  have hh (j : ZMod 5) :
      character v l j * (D*(e^j.val*c j)) = D*((e*w)^j.val*c j) := by
    rw [character, mul_pow]
    unfold w
    ring
  have hx : (∑ j : ZMod 5, character v l j * (if j = 2 then e^2*(D-K) else 0)) =
      character v l 2 * (e^2*(D-K)) := by
    rw [Finset.sum_eq_single (2 : ZMod 5)]
    · rw [ite_eq_left rfl]
    · intro j _ hj
      rw [ite_eq_right hj, mul_zero]
    · simp
  simp only [transform, fifth, mul_add, Finset.sum_add_distrib, hh]
  rw [hx, ← Finset.mul_sum, hc _ (mul_ne_zero he hn), character,
    show (2 : ZMod 5).val = 2 by decide]
  unfold w
  ring

theorem off_zero (hv : IsPrimitiveRoot v 5) {g : ZMod 5 → ℂ}
    (hg : ∀ l, l ≠ 0 → transform v g l = 0) (j : ZMod 5) : g j = g 2 := by
  have hh (a : ZMod 5) : (5 : ℂ) * g a = transform v g 0 := by
    rw [← show ((5 : ℕ) : ℂ) = 5 by rfl, ← dual hv g a, Finset.sum_eq_single (0 : ZMod 5)]
    · simp [character]
    · intro l _ hl
      rw [hg l hl, mul_zero]
    · simp
  exact mul_left_cancel₀ (by norm_num : (5 : ℂ) ≠ 0) ((hh j).trans (hh 2).symm)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
