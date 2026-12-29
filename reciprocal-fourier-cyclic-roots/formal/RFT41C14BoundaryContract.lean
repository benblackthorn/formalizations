module

public import RFT41C14BoundaryDyad

public section

/- Normalize both relations by exactly the same column translation.
   For a row frequency k its nonzero global factor is ψ(−km). -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
open RF.T41.Fourteen.PhysicalLength.Chirp
open scoped Classical

variable {q : ℂ}

theorem line_zero (hq : IsPrimitiveRoot q 14) (Z : Layer) (m k i j : K)
    (a b : ℂ) (y : Slice)
    (at_key : ∀ t, y t = (stripe Z t:ℂ) * (ψ q (i*t)*a + ψ q (j*t)*b))
    (zero : (∑ t, ψ q (k*t) * y t) = 0) :
    test q Z m (k+i) * (ψ q (i*m)*a) + test q Z m (k+j) * (ψ q (j*m)*b) = 0 := by
  calc
    _ = ψ q (-(k*m)) * (∑ t, ψ q (k*t) * y t) := by
      rw [test,test,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      have e (u : K) :
          ψ q ((k+u)*(t-m))*ψ q (u*m) = ψ q (-(k*m))*ψ q (k*t)*ψ q (u*t) := by
        rw [← ψ_add hq,← ψ_add hq,← ψ_add hq]
        congr 1
        ring
      rw [at_key t]
      calc
        _ = (stripe Z t:ℂ) * ((ψ q ((k+i)*(t-m))*ψ q (i*m))*a +
          (ψ q ((k+j)*(t-m))*ψ q (j*m))*b) := by ring
        _ = _ := by rw [e i,e j]; ring
    _ = 0 := by rw [zero,mul_zero]

variable {M N Y Z : Layer} {w v l s : Slice}

theorem Wire.row_test (h : Wire q M N Y Z w v l s) (hq : IsPrimitiveRoot q 14)
    {p r : K} (pr : p ≠ r) (miss : Mᶜ = {p,r}) (m k : K) (hit : k ∈ N)
    (sign : ∀ t, (l-s) t = (stripe Z t:ℂ)*(l+s) t) :
    test q Z m (k-p) * (ψ q ((-p)*m)*image q (l+s) p) +
    test q Z m (k-r) * (ψ q ((-r)*m)*image q (l+s) r) = 0 := by
  rw [sub_eq_add_neg k p,sub_eq_add_neg k r]
  apply line_zero hq Z m k (-p) (-r) _ _ (fun t => 7*(l-s) t)
  · intro t
    rw [← h.right_pair hq pr miss t,sign]
    ring
  · calc
      _ = 7 * image q (l-s) k := by
        rw [image_eq hq,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        rw [mul_comm t k]; ring
      _ = 0 := by rw [(h.slim k).mp hit,mul_zero]

theorem Wire.col_test (h : Wire q M N Y Z w v l s) (hq : IsPrimitiveRoot q 14)
    {i j : K} (ne : i ≠ j) (pair : N = {i,j}) (m p : K) (out : p ∉ M)
    (sign : ∀ t, image q w t + (stripe Z t:ℂ)*image q v t = 0) :
    test q Z m (i-p) * (ψ q (i*m)*v i) + test q Z m (j-p) * (ψ q (j*m)*v j) = 0 := by
  rw [show i-p = -p+i by ring,show j-p = -p+j by ring]
  apply line_zero hq Z m (-p) i j _ _ (fun t => -image q w t)
  · intro t
    rw [← h.left_pair hq ne pair t]
    have eq : image q w t = -((stripe Z t:ℂ) * image q v t) := by
      rw [← zero_sub]
      exact eq_sub_iff_add_eq.mpr (sign t)
    rw [eq,neg_neg]
  · have z : w p = 0 := Classical.byContradiction fun nz => out ((h.long p).mp nz)
    simp only [mul_neg,Finset.sum_neg_distrib]
    rw [inverse hq,z,mul_zero,neg_zero]

end RF.T41.Fourteen.PhysicalLength.Nonresonant.Test
