module

public import BHT10PrimeTransform

public section

/- The exact plane transform at (-k,π(j)). No rank lemma is used. -/
noncomputable section

namespace BHT10.Fourier

variable {p : ℕ} [Fact p.Prime]

/-- Two-variable Fourier transform with frequencies `-k` and `j⁻¹`. -/
def plane (f : ZMod p → ZMod p → ℂ) (j k : ZMod p) : ℂ :=
  ft (fun b => ft (fun a => f a b) (-k)) j⁻¹

theorem plane_injective : Function.Injective (plane (p := p)) := by
  intro f g h
  have h₁ (k : ZMod p) :
      (fun b => ft (fun a => f a b) (-k)) = fun b => ft (fun a => g a b) (-k) := by
    apply ft_injective
    funext d
    have e := congrFun (congrFun h d⁻¹) k
    simpa only [plane, inv_inv] using e
  funext a b
  have e : (fun u => f u b) = fun u => g u b := by
    apply ft_injective
    funext d
    simpa only [neg_neg] using congrFun (h₁ (-d)) b
  exact congrFun e a

private theorem ft_sum (f : ZMod p → ZMod p → ℂ) (k : ZMod p) :
    ft (fun a => ∑ t, f t a) k = ∑ t, ft (f t) k := by
  simp only [ft, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem plane_sum (f : ZMod p → ZMod p → ZMod p → ℂ) (j k : ZMod p) :
    plane (fun a b => ∑ t, f t a b) j k = ∑ t, plane (f t) j k := by
  unfold plane
  have h (b : ZMod p) :
      ft (fun a => ∑ t, f t a b) (-k) = ∑ t, ft (fun a => f t a b) (-k) :=
    ft_sum (fun t a => f t a b) (-k)
  simp only [h]
  exact ft_sum (fun t b => ft (fun a => f t a b) (-k)) j⁻¹

theorem plane_outer (f g : ZMod p → ℂ) (j k : ZMod p) :
    plane (fun a b => f a * g b) j k = ft f (-k) * ft g j⁻¹ := by
  unfold plane
  have h (b : ZMod p) :
      ft (fun a => f a * g b) (-k) = ft f (-k) * g b := by
    simp only [ft, Finset.sum_mul, mul_assoc]
  simp only [h, ft_smul]

theorem ft_pure (c d : ZMod p) :
    ft (fun a => mark (a * c)) d = if d + c = 0 then (p : ℂ) else 0 := by
  simp only [ft, ← mark_add, ← mul_add]
  exact ortho (d + c)

theorem ft_shift (c d : ZMod p) (f : ZMod p → ℝ) :
    ft (fun a => mark (a * c) * (f a : ℂ)) d = wave f (d + c) := by
  simp only [wave, ft, ← mul_assoc, ← mark_add, ← mul_add]

/-- Real-valued array on one pair of prime residue blocks. -/
abbrev Sheet (p : ℕ) := ZMod p → ZMod p → ℝ

/-- Mixed character sum weighted by the upper difference array. -/
@[expose] def leftData (A : Sheet p) (a b : ZMod p) : ℂ :=
  ∑ t : ZMod p, (mark (a * t) * (A a t : ℂ)) * mark (b * (-t⁻¹))

/-- Mixed character sum weighted by the lower difference array. -/
@[expose] def rightData (B : Sheet p) (a b : ZMod p) : ℂ :=
  ∑ t : ZMod p, mark (a * t) * (mark (b * (-t⁻¹)) * (B b t : ℂ))

/-- Fourier sample of the upper array at the difference of two column labels. -/
@[expose] def leftRead (A : Sheet p) (x : ZMod p × ZMod p) : ℂ :=
  wave (fun a => A a x.1) (x.1 - x.2)

/-- Fourier sample of the lower array at the difference of their reciprocals. -/
@[expose] def rightRead (B : Sheet p) (x : ZMod p × ZMod p) : ℂ :=
  wave (fun b => B b x.2) (x.1⁻¹ - x.2⁻¹)

theorem plane_left (A : Sheet p) (j k : ZMod p) :
    plane (leftData A) j k = (p : ℂ) * leftRead A (j, k) := by
  let g (t a b : ZMod p) := (mark (a * t) * (A a t : ℂ)) * mark (b * (-t⁻¹))
  have e (t : ZMod p) : plane (g t) j k =
      wave (fun a => A a t) (-k + t) *
        (if j⁻¹ + -t⁻¹ = 0 then (p : ℂ) else 0) := by
    have h := plane_outer (fun a => mark (a * t) * (A a t : ℂ))
      (fun b => mark (b * (-t⁻¹))) j k
    rw [ft_pure, ft_shift t (-k) (fun a => A a t)] at h
    exact h
  change plane (fun a b => ∑ t, g t a b) j k = _
  rw [plane_sum g, Finset.sum_eq_single j]
  · rw [e, add_neg_cancel, ite_eq_left rfl, mul_comm, show -k + j = j - k by ring]; rfl
  · intro t _ ht
    have hn : j⁻¹ + -t⁻¹ ≠ 0 := by
      intro h
      have q : j⁻¹ = t⁻¹ := sub_eq_zero.mp (by rw [sub_eq_add_neg, h])
      exact ht (by simpa only [inv_inv] using congrArg (fun z : ZMod p => z⁻¹) q.symm)
    rw [e, ite_eq_right hn, mul_zero]
  · simp

theorem plane_right (B : Sheet p) (j k : ZMod p) :
    plane (rightData B) j k = (p : ℂ) * rightRead B (j, k) := by
  let g (t a b : ZMod p) := mark (a * t) * (mark (b * (-t⁻¹)) * (B b t : ℂ))
  have e (t : ZMod p) : plane (g t) j k =
      (if -k + t = 0 then (p : ℂ) else 0) *
        wave (fun b => B b t) (j⁻¹ + -t⁻¹) := by
    have h := plane_outer (fun a => mark (a * t))
      (fun b => mark (b * (-t⁻¹)) * (B b t : ℂ)) j k
    rw [ft_pure, ft_shift (-t⁻¹) j⁻¹ (fun b => B b t)] at h
    exact h
  change plane (fun a b => ∑ t, g t a b) j k = _
  rw [plane_sum g, Finset.sum_eq_single k]
  · rw [e, neg_add_cancel, ite_eq_left rfl, ← sub_eq_add_neg]; rfl
  · intro t _ ht
    have hn : -k + t ≠ 0 := by
      intro h
      exact ht (sub_eq_zero.mp (by rw [sub_eq_add_neg, add_comm, h]))
    rw [e, ite_eq_right hn, zero_mul]
  · simp

end BHT10.Fourier
