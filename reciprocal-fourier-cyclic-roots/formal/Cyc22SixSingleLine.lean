module

public import Mathlib.Analysis.Complex.Basic

/-! Two points of the same period and a third of the opposite period. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

/-- True: squares with 1 removed. False: one plus nonsquares with 0 removed. -/
@[expose] noncomputable def periodLine (e : Bool) (p x : ℂ) : ℂ :=
  if e then p - x else x * p - 1

private theorem two_points {a b c d u v : ℂ} (hne : u ≠ v)
    (hu : a + b * u = c + d * u) (hv : a + b * v = c + d * v) :
    a = c ∧ b = d := by
  have h : (b - d) * (u - v) = 0 := by
    calc
      _ = (a + b*u - (c + d*u)) - (a + b*v - (c + d*v)) := by ring
      _ = 0 := by rw [hu, hv, sub_self, sub_self, sub_self]
  have hd : b = d := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne))
  rw [hd] at hu
  exact ⟨add_right_cancel hu, hd⟩

private theorem unequal (e : Bool) {r s x : ℂ} (hne : r ≠ s) (hx : x ≠ 0) :
    periodLine e r x ≠ periodLine e s x := by
  intro he
  have h : (r - s) * (if e then (1 : ℂ) else x) = 0 := by
    calc
      _ = periodLine e r x - periodLine e s x := by
        cases e <;> simp [periodLine]; ring
      _ = 0 := sub_eq_zero.mpr he
  have ht : (if e then (1 : ℂ) else x) ≠ 0 := by split; exact one_ne_zero; exact hx
  exact (mul_ne_zero (sub_ne_zero.mpr hne) ht) h

/-- The minority coefficient at the unshared residue must vanish.
The residual at one specified hole, not both, is forced to be minus one. -/
theorem three_points (e : Bool) {a c b p r s z u v w : ℂ}
    (huv : u ≠ v) (hrs : r ≠ s) (hz : z ≠ 0) (hw : w ≠ 0)
    (h₁ : a + c*u = periodLine e p u + 2*b * periodLine e r (z*u))
    (h₂ : a + c*v = periodLine e p v + 2*b * periodLine e r (z*v))
    (h₃ : a + c*w = periodLine e p w + 2*b * periodLine e s (z*w)) :
    b = 0 ∧ (if e then c else a) = -1 := by
  let f := fun t : ℂ => periodLine e p t + 2*b * periodLine e r (z*t)
  have hf (t : ℂ) : f t = f 0 + (f 1 - f 0) * t := by
    cases e <;> simp [f, periodLine] <;> ring
  have h := two_points huv (h₁.trans (hf u)) (h₂.trans (hf v))
  have he : f w = a + c*w := by
    calc
      _ = f 0 + (f 1 - f 0) * w := hf w
      _ = _ := by rw [h.1, h.2]
  have hm : 2*b * periodLine e r (z*w) = 2*b * periodLine e s (z*w) := by
    unfold f at he
    exact add_left_cancel (he.trans h₃)
  have hb : b = 0 := by
    by_contra hn
    exact unequal e hrs (mul_ne_zero hz hw)
      (mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hn) hm)
  refine ⟨hb, ?_⟩
  rw [h.1, h.2]
  cases e <;> simp [f, periodLine, hb]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
