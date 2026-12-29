module

public import Cyc22EraseSlopeLines

public section

/- First derivatives at the original raw residue. The equations
   imposed on a probe are exactly the trimmed 67 rows. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
open scoped BigOperators Classical

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}

attribute [local irreducible] roster trimmed

/-- Complex derivation at the marked point that kills the trimmed equations. -/
structure Probe (c : Choice q k h w) where
  /-- Complex-valued linear map underlying the point derivation. -/
  d : Poly →ₗ[ℂ] ℂ
  product : ∀ x y, d (x*y) = pt q h w x*d y + pt q h w y*d x
  kills : ∀ i, d (trimmed c i) = 0

variable {c : Choice q k h w}

theorem Probe.one (v : Probe c) : v.d 1 = 0 := by
  have t := v.product 1 1
  rw [one_mul,map_one (pt q h w),one_mul] at t
  exact (add_left_cancel ((add_zero (v.d 1)).trans t)).symm

theorem Probe.constant (v : Probe c) (b : ℂ) : v.d (scalar b) = 0 := by
  have e : scalar b = b • (1 : Poly) := by rw [Algebra.smul_def,mul_one]
  rw [e,map_smul,v.one,smul_zero]

/-- Ideal of simultaneous zeros of point evaluation and the probe derivative. -/
@[expose] def Probe.null (v : Probe c) : Ideal Poly where
  carrier := {z | pt q h w z = 0 ∧ v.d z = 0}
  zero_mem' := ⟨map_zero _,map_zero _⟩
  add_mem' := by
    rintro x y ⟨hx,dx⟩ ⟨hy,dy⟩
    exact ⟨by rw [map_add,hx,hy,zero_add],by rw [map_add,dx,dy,zero_add]⟩
  smul_mem' := by
    rintro x y ⟨hy,dy⟩
    change pt q h w (x*y) = 0 ∧ v.d (x*y) = 0
    rw [map_mul,hy,mul_zero,v.product,dy,hy,mul_zero,zero_mul,zero_add]
    exact ⟨rfl,rfl⟩

theorem Probe.zero_raw (v : Probe c) (m : Marks q k h w)
    (hq : IsPrimitiveRoot q 22) (i : Row) : v.d (equation c i) = 0 := by
  have sub : cut c ≤ v.null := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨pt_trimmed c m hq j,v.kills j⟩
  have e : v.d (lp q k w c.L*equation c i) = 0 :=
    (sub (clear_raw c m _ (Ideal.subset_span ⟨i,rfl⟩))).2
  rw [v.product,pt_equation c m hq,zero_mul,add_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (pt_weight c m)

theorem Probe.gauge (v : Probe c) (m : Marks q k h w)
    (hq : IsPrimitiveRoot q 22) : v.d (Xv c.L) = 0 ∧ v.d (Dv c.I) = 0 := by
  have ex := v.zero_raw m hq .normalize
  have ed := v.zero_raw m hq .conormal
  change v.d (Xv c.L - scalar (wave q w c.L)) = 0 at ex
  change v.d (Dv c.I - scalar (h c.I)) = 0 at ed
  rw [map_sub,v.constant,sub_zero] at ex ed
  exact ⟨ex,ed⟩

theorem Probe.fixed_sum (v : Probe c) (b : G → ℂ) (f : G → Poly) :
    v.d (∑ i, scalar (b i)*f i) = ∑ i, b i*v.d (f i) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [v.product,v.constant,pt_c q h w,mul_zero,add_zero]

theorem Probe.fwd_slot (v : Probe c) (j : G) :
    v.d (Yv q j) = fwd q (v.d ∘ Xv) j :=
  v.fixed_sum (phase q j) Xv

theorem Probe.dual_row (v : Probe c) (m : Marks q k h w)
    (hq : IsPrimitiveRoot q 22) (i : G) :
    v.d (Dv i) + dual q (v.d ∘ Uv) i = 0 := by
  have e := v.zero_raw m hq (.annihilate i)
  change v.d (Dv i + ∑ j, scalar (phase q j i)*Uv j) = 0 at e
  rw [map_add,v.fixed_sum (fun j => phase q j i) Uv] at e
  exact e

theorem Probe.time (v : Probe c) (m : Marks q k h w)
    (hq : IsPrimitiveRoot q 22) (i : G) :
    wave q w i * v.d (Dv i) + h i * v.d (Xv i) = v.d vr := by
  have e := v.zero_raw m hq (.time i)
  change v.d (Xv i*Dv i-vr*α c i) = 0 at e
  have eα : pt q h w (α c i) = 1 := by
    rw [α,map_add,map_mul,pt_s q h w,zero_mul,add_zero,map_one]
  rw [map_sub,sub_eq_zero,v.product,v.product,pt_x q h w,pt_d q h w,
    pt_r q h w,zero_mul,zero_add,eα,one_mul] at e
  exact e

theorem Probe.freq (v : Probe c) (m : Marks q k h w)
    (hq : IsPrimitiveRoot q 22) (j : G) :
    wave q (wave q w) j * v.d (Uv j) + u0 q h j * fwd q (v.d ∘ Xv) j = -v.d vr := by
  have e := v.zero_raw m hq (.freq j)
  change v.d (Yv q j*Uv j-vr*β c j) = 0 at e
  have eβ : pt q h w (β c j) = -1 := by
    rw [β,map_add,map_mul,pt_s q h w,zero_mul,add_zero,map_neg,map_one]
  rw [map_sub,sub_eq_zero,v.product,v.product,pt_y q h w,pt_u q h w,
    pt_r q h w,zero_mul,zero_add,eβ,neg_one_mul,v.fwd_slot] at e
  exact e

end Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
end
