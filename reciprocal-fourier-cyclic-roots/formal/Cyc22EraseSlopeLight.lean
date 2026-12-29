module

public import Cyc22EraseSlopeProbe

public section

/- Differentiate each excluded product through X_i P_i=x_i Z
   or Y_j Q_j=y_j Z. No formula for the derivative of Z and
   no division by a heavy coordinate is needed. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
open scoped BigOperators Classical

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}

variable {c : Choice q k h w}

theorem Probe.omit (v : Probe c) (f g : Poly) (x : ℂ) (nx : x ≠ 0)
    (px : pt q h w g = x) (pf : pt q h w f = pt q h w (den q k)) (e : f*g = scalar x*den q k) :
    v.d f = v.d (den q k) - pt q h w (den q k)*(v.d g/x) := by
  have t := congrArg v.d e
  rw [v.product,v.product,px,pf,pt_c q h w,v.constant,mul_zero,add_zero] at t
  apply mul_right_cancel₀ nx
  rw [sub_mul,mul_assoc,div_mul_cancel₀ _ nx]
  calc
    _ = (pt q h w (den q k)*v.d g+x*v.d f) - pt q h w (den q k)*v.d g := by ring
    _ = _ := by rw [t,mul_comm x]

theorem Probe.left_light (v : Probe c) (m : Marks q k h w) (i : G) (hi : i ∈ (A q k)ᶜ) :
    v.d (lp q k w i*α c i) =
      pt q h w (den q k)*(c.μ i*v.d vs) - pt q h w (den q k)*(v.d (Xv i)/wave q w i) +
      v.d (den q k) := by
  have nx : wave q w i ≠ 0 := fun z => Finset.mem_compl.mp hi ((m.time i).mp z)
  have dv := v.omit _ _ _ nx (pt_x q h w i) (pt_lp m i hi) (lp_mul m i)
  have ea : pt q h w (α c i) = 1 := by
    rw [α,map_add,map_mul,pt_s q h w,zero_mul,add_zero,map_one]
  have da : v.d (α c i) = c.μ i*v.d vs := by
    rw [α,map_add,v.one,zero_add,v.product,pt_s q h w,zero_mul,zero_add,pt_c q h w]
  rw [v.product,pt_lp m i hi,ea,da,dv]
  ring

theorem Probe.right_light (v : Probe c) (m : Marks q k h w) (j : G) (hj : j ∈ (B q k)ᶜ) :
    v.d (rp q k w j*β c j) =
      pt q h w (den q k)*(c.ν j*v.d vs) +
      pt q h w (den q k)*(fwd q (v.d ∘ Xv) j/wave q (wave q w) j) - v.d (den q k) := by
  have ny : wave q (wave q w) j ≠ 0 := fun z => Finset.mem_compl.mp hj ((m.freq j).mp z)
  have dv := v.omit _ _ _ ny (pt_y q h w j) (pt_rp m j hj) (rp_mul m j)
  have eb : pt q h w (β c j) = -1 := by
    rw [β,map_add,map_mul,pt_s q h w,zero_mul,add_zero,map_neg,map_one]
  have db : v.d (β c j) = c.ν j*v.d vs := by
    rw [β,map_add,map_neg,v.one,neg_zero,zero_add,v.product,
      pt_s q h w,zero_mul,zero_add,pt_c q h w]
  rw [v.product,pt_rp m j hj,eb,db,dv,v.fwd_slot]
  ring

theorem Probe.left_sum (v : Probe c) (m : Marks q k h w) :
    (∑ i, v.d (lp q k w i*α c i)) =
      pt q h w (den q k)*((∑ i ∈ (A q k)ᶜ, c.μ i)*v.d vs -
        ∑ i ∈ (A q k)ᶜ, v.d (Xv i)/wave q w i) +
      (((A q k)ᶜ).card : ℂ)*v.d (den q k) := by
  have zero : (∑ i ∈ A q k, v.d (lp q k w i*α c i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [lp_heavy m i hi,zero_mul,map_zero]
  have count : (((A q k)ᶜ).card : ℂ)*v.d (den q k) =
      ∑ _i ∈ (A q k)ᶜ, v.d (den q k) := by rw [Finset.sum_const,nsmul_eq_mul]
  rw [split_sum (A q k),zero,zero_add,count,Finset.sum_mul,mul_sub,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (v.left_light m)

theorem Probe.right_sum (v : Probe c) (m : Marks q k h w) :
    (∑ j, v.d (rp q k w j*β c j)) =
      pt q h w (den q k)*((∑ j ∈ (B q k)ᶜ, c.ν j)*v.d vs +
        ∑ j ∈ (B q k)ᶜ, fwd q (v.d ∘ Xv) j/wave q (wave q w) j) -
      (((B q k)ᶜ).card : ℂ)*v.d (den q k) := by
  have zero : (∑ j ∈ B q k, v.d (rp q k w j*β c j)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [rp_heavy m j hj,zero_mul,map_zero]
  have count : (((B q k)ᶜ).card : ℂ)*v.d (den q k) =
      ∑ _j ∈ (B q k)ᶜ, v.d (den q k) := by rw [Finset.sum_const,nsmul_eq_mul]
  rw [split_sum (B q k),zero,zero_add,count,Finset.sum_mul,mul_add,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (v.right_light m)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
end
