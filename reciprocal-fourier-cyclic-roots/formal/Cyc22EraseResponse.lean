module

public import Cyc22EraseRadial

public section

/- The heavy rows determine the time increment modulo the marked
   primal line. The two light sums have the same constant shift. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving
open scoped BigOperators Classical

variable {R S : Type} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]

theorem residual_wave (q : ℂ) (v a : G → ℂ) (t : ℂ) (j : G) :
    fwd q (fun i => v i - t*a i) j = fwd q v j - t*fwd q a j := by
  simp only [fwd,Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem mix_wave (q : ℂ) (v a x : G → ℂ) (t c : ℂ)
    (form : ∀ i, v i = t*a i + c*x i) (j : G) :
    fwd q v j = t*fwd q a j + c*fwd q x j := by
  simp only [fwd,Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [form]
  ring

theorem light_shift (T : Finset G) (v a x : G → ℂ) (t c : ℂ)
    (form : ∀ i, v i = t*a i + c*x i)
    (nonzero : ∀ i ∈ Tᶜ, x i ≠ 0) :
    (∑ i ∈ Tᶜ, v i / x i) =
    t*(∑ i ∈ Tᶜ, a i / x i) + ((Tᶜ).card : ℂ)*c := by
  have count : ((Tᶜ).card : ℂ)*c = ∑ _i ∈ Tᶜ, c := by
    rw [Finset.sum_const,nsmul_eq_mul]
  rw [Finset.mul_sum,count,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [form,add_div]
  simp only [div_eq_mul_inv,mul_assoc,mul_inv_cancel₀ (nonzero i hi),mul_one]

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}

theorem scalar_response (lin : Kernels q k h w) (data : radialData q k h w a)
    (read : fwd q a = wave q a)
    (v : G → ℂ) (t : ℂ)
    (time : ∀ i ∈ A q k, h i * v i = t)
    (freq : ∀ j ∈ B q k, u0 q h j * fwd q v j = -t) :
    ∃ c : ℂ, ∀ i, v i = t*a i + c*wave q w i := by
  have xt : ∀ i ∈ A q k, v i - t*a i = 0 := by
    intro i hi
    have one := data.2.1 i hi
    have nz : h i ≠ 0 := by
      intro z
      rw [z,zero_mul] at one
      exact zero_ne_one one
    apply mul_left_cancel₀ nz
    rw [mul_sub,time i hi,mul_left_comm (h i),one,mul_one,sub_self,mul_zero]
  have yt : ∀ j ∈ B q k, fwd q (fun i => v i - t*a i) j = 0 := by
    intro j hj
    have neg := data.2.2.1 j hj
    have nz : u0 q h j ≠ 0 := by
      intro z
      rw [z,zero_mul] at neg
      exact (neg_ne_zero.mpr one_ne_zero) neg.symm
    rw [residual_wave,read]
    apply mul_left_cancel₀ nz
    rw [mul_sub,freq j hj,mul_left_comm (u0 q h j),neg,mul_neg,mul_one,
      sub_self,mul_zero]
  obtain ⟨c,e⟩ := lin.primal (fun i => v i - t*a i) xt yt
  exact ⟨c,fun i => (sub_eq_iff_eq_add.mp (e i)).trans (add_comm _ _)⟩

end Cyc22.LengthInterface.Erasure.Moving
end
