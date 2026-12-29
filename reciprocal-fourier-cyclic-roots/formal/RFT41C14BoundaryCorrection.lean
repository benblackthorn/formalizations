module

public import RFT41C14BoundaryRatios

public section

/- At all keys except i the two rows differ by stripe Z. Restore
   the missing value before using the two true Fourier equations. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

/-- Character moment of a slice at the specified frequency. -/
@[expose] def momentAt (q : ℂ) (k : K) (f : Slice) := ∑ t, ψ q (k*t)*f t

theorem correction (hq : IsPrimitiveRoot q 14) (k i : K) (Z : Layer) (f g : Slice)
    (out : i ∉ Z) (law : ∀ t, t ≠ i → g t = (stripe Z t:ℂ)*f t)
    (van : momentAt q k g = 0) (refvan : momentAt q k f = 0)
    (loop : ψ q (k*i)*f i + (∑ t ∈ Z, ψ q (k*t)*f t) = 0) :
    g i + f i = 0 := by
  let D := fun t : K => ψ q (k*t)*g t - (stripe Z t:ℂ)*(ψ q (k*t)*f t)
  have eq : (∑ t, D t) = D i := by
    apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    intro t _ ne
    unfold D
    rw [law t ne]
    ring
  have a : (∑ t, D t) = 2*(∑ t ∈ Z, ψ q (k*t)*f t) := by
    unfold D
    unfold momentAt at van refvan
    rw [Finset.sum_sub_distrib,van,stripe_sum,refvan]
    ring
  have b : D i = ψ q (k*i)*(g i-f i) := by simp [D,stripe,out,mul_sub]
  have z : ψ q (k*i)*(g i+f i) = 0 := by
    calc
      _ = ψ q (k*i)*(g i-f i) + 2*(ψ q (k*i)*f i) := by ring
      _ = 2*(ψ q (k*i)*f i + (∑ t ∈ Z, ψ q (k*t)*f t)) := by
        rw [← b,← eq,a]
        ring
      _ = 0 := by rw [loop,mul_zero]
  exact (mul_eq_zero.mp z).resolve_left (ψ_ne hq _)

/-- Sum of the two exponents with a displacement in the second term. -/
@[expose] def powerIndex (k u d t : K) := k*t+u*(t-d)

theorem fan_term (hq : IsPrimitiveRoot q 14) (k u a d t : K) (C : ℂ) :
    ψ q (k*t) * (C * fan q u a (t-d)) =
    C * (ψ q (powerIndex k (u+a) d t) - ψ q (powerIndex k (u-a) d t)) := by
  rw [fan,powerIndex,powerIndex,ψ_add hq,ψ_add hq]
  ring

theorem fan_total (hq : IsPrimitiveRoot q 14) (k u a d : K) (C : ℂ)
    (up : k + (u+a) ≠ 0) (down : k + (u-a) ≠ 0) :
    momentAt q k (fun t => C * fan q u a (t-d)) = 0 := by
  have zero (r : K) (nr : k+r ≠ 0) :
      (∑ t, ψ q (powerIndex k r d t)) = 0 := by
    have tr (t : K) : ψ q (powerIndex k r d t) =
        ψ q (-(r*d)) * ψ q ((k+r)*t) := by
      rw [← ψ_add hq,powerIndex]
      congr 1
      ring
    simp only [tr]
    rw [← Finset.mul_sum,wave_sum hq,ite_eq_right nr,mul_zero]
  unfold momentAt
  simp only [fan_term hq]
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,zero _ up,zero _ down,sub_zero,mul_zero]

theorem three_cycle (hq : IsPrimitiveRoot q 14) (k u a d i y z : K) (C : ℂ)
    (yz : y ≠ z)
    (a₁ : powerIndex k (u+a) d i = powerIndex k (u-a) d y)
    (a₂ : powerIndex k (u+a) d y = powerIndex k (u-a) d z)
    (a₃ : powerIndex k (u+a) d z = powerIndex k (u-a) d i) :
    ψ q (k*i) * (C * fan q u a (i-d)) +
      (∑ t ∈ ({y,z}:Layer), ψ q (k*t)*(C * fan q u a (t-d))) = 0 := by
  rw [Finset.sum_insert (show y ∉ ({z}:Layer) by simp [yz]),Finset.sum_singleton]
  simp only [fan_term hq,a₁,a₂,a₃]
  ring

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
