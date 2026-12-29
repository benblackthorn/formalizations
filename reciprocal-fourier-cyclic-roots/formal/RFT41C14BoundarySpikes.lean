module

public import RFT41C14BoundaryApart

public section

/- Nonzero dilation is applied to the ORIGINAL ordered labels;
   the primitive q is never replaced. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

attribute [local instance] RF.T41.Fourteen.primeSeven

/-- Affine permutation defined by the nonzero step and starting point. -/
@[expose] def shift (e d : K) (hd : d ≠ 0) : Equiv.Perm K where
  toFun t := e+d*t
  invFun t := d⁻¹*(t-e)
  left_inv t := by
    change d⁻¹ * (e+d*t-e) = t
    rw [add_sub_cancel_left,← mul_assoc,inv_mul_cancel₀ hd,one_mul]
  right_inv t := by
    change e + d * (d⁻¹ * (t-e)) = t
    rw [← mul_assoc,mul_inv_cancel₀ hd,one_mul]
    ring

theorem move_sum (a b : K) (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 5) :
    (∑ t : K,(a+b*t)^k) = 0 := by
  by_cases z : b = 0
  · rw [z]
    simp [ZMod.card,show (7:K) = 0 by decide]
  rw [← power_sum lo hi]
  exact Fintype.sum_equiv (shift a b z) _ _ (fun _ => rfl)

/-- Difference of two waves at frequencies offset symmetrically about a centre. -/
@[expose] def fan (q : ℂ) (u h t : K) : ℂ := ψ q ((u+h)*t) - ψ q ((u-h)*t)

/-- Affine combination of the displaced endpoints. -/
@[expose] def mix (p a n b t : K) : K := (-p+a)*(t-1)+(n+b)*t

/-- Mixed difference of four powers under both choices of endpoint signs. -/
@[expose] def box (k : ℕ) (p a n b t : K) : K :=
  (mix p a n b t ^ k - mix p a n (-b) t ^ k) -
  (mix p (-a) n b t ^ k - mix p (-a) n (-b) t ^ k)

/-- Signed sum of products of the two symmetric wave differences. -/
@[expose] def spikes (q : ℂ) (Z : Layer) (p a n b : K) : ℂ :=
  ∑ t, (stripe Z t:ℂ) * (fan q (-p) a (t-1) * fan q n b t)

theorem spike_digit (hq : IsPrimitiveRoot q 14) (p a n b : K)
    (y z : K) (yz : y ≠ z) (eq : spikes q {y,z} p a n b = 0)
    (k : ℕ) (lo : 1 ≤ k) (hi : k ≤ 5) :
    box k p a n b y + box k p a n b z = 0 := by
  let atom := fun u v t => Lift.atom q k (mix p u n v t)
  have H := Lift.sum _ _ _ fun t =>
    (((atom a b t).sub (atom a (-b) t)).sub
      ((atom (-a) b t).sub (atom (-a) (-b) t))).scale (stripe {y,z} t)
  have zero :
      (∑ t, (stripe {y,z} t:ℂ) *
        ((ψ q (mix p a n b t) - ψ q (mix p a n (-b) t)) -
         (ψ q (mix p (-a) n b t) - ψ q (mix p (-a) n (-b) t)))) = 0 := by
    rw [← eq,spikes]
    apply Finset.sum_congr rfl
    intro t _
    simp only [mix,ψ_add hq,fan,sub_eq_add_neg]
    ring
  have lifted : (∑ t, (stripe {y,z} t:K) * box k p a n b t) = 0 :=
    H.digit hq lo hi zero
  have term (u v : K) : (∑ t, mix p u n v t ^ k) = 0 := by
    have ident (t : K) : mix p u n v t = (p-u)+(-p+u+n+v)*t := by rw [mix]; ring
    simp only [ident]
    exact move_sum _ _ k lo hi
  have total : (∑ t, box k p a n b t) = 0 := by
    simp only [box,Finset.sum_sub_distrib,term,sub_zero]
  rw [stripe_sum,total,Finset.sum_insert (show y ∉ ({z}:Layer) by simp [yz]),
    Finset.sum_singleton,zero_sub,neg_eq_zero] at lifted
  exact (mul_eq_zero.mp lifted).resolve_left (by decide)

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
