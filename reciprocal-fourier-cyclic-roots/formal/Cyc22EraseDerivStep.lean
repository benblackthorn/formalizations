module

public import Cyc22EraseDerivRecover

public section

/- Explicit polynomial input: no saturation or membership
   conclusion is a field. Only the 67 trimmed rows must be killed.
   No condition D(I_raw) ⊆ I_raw is used or implied. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
open scoped BigOperators Classical

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}

attribute [local irreducible] roster trimmed
/-- Derivation killing the trimmed equations with nonzero radial derivative at the point. -/
structure Tangent (c : Choice q k h w) where
  /-- Polynomial-valued complex linear map underlying the tangent derivation. -/
  D : Poly →ₗ[ℂ] Poly
  product : ∀ x y, D (x*y) = D x*y+x*D y
  kills : ∀ i, D (trimmed c i) = 0
  slope : pt q h w (D vr) ≠ 0

variable {c : Choice q k h w}

/-- Elements of the cut ideal whose derivatives also lie in that ideal. -/
@[expose] def Tangent.stable (v : Tangent c) : Ideal Poly where
  carrier := {z | z ∈ cut c ∧ v.D z ∈ cut c}
  zero_mem' := ⟨(cut c).zero_mem,by rw [map_zero]; exact (cut c).zero_mem⟩
  add_mem' := by
    rintro x y ⟨hx,dx⟩ ⟨hy,dy⟩
    exact ⟨(cut c).add_mem hx hy,by rw [map_add]; exact (cut c).add_mem dx dy⟩
  smul_mem' := by
    rintro x y ⟨hy,dy⟩
    refine ⟨(cut c).smul_mem x hy,?_⟩
    change v.D (x*y) ∈ cut c
    rw [v.product]
    exact (cut c).add_mem ((cut c).smul_mem _ hy) ((cut c).smul_mem _ dy)

theorem Tangent.intact (v : Tangent c) (x : Poly) (hx : x ∈ cut c) :
    v.D x ∈ cut c := by
  have sub : cut c ≤ v.stable := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨Ideal.subset_span ⟨i,rfl⟩,?_⟩
    rw [v.kills]
    exact (cut c).zero_mem
  exact (sub hx).2

theorem Tangent.lower (v : Tangent c) (n : ℕ) (z : Poly) :
    v.D (vr^(n+1)*z) =
      vr^n*(((n+1 : ℕ) : Poly)*v.D vr*z + vr*v.D z) := by
  induction n with
  | zero => simp only [zero_add,pow_one,v.product,pow_zero,Nat.cast_one,one_mul]
  | succ n ih =>
    have ct : ((n.succ+1 : ℕ) : Poly) = ((n+1 : ℕ) : Poly) + 1 := by
      rw [Nat.cast_add,Nat.cast_one]
    rw [pow_succ' vr n.succ,mul_assoc,v.product,ih,ct,pow_succ vr n]
    ring

theorem Tangent.zero_at (v : Tangent c) (m : Marks q k h w)
    (hq : IsPrimitiveRoot q 22) (n : ℕ) (z : Poly) (hz : vr^n*z ∈ cut c) :
    pt q h w z = 0 := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero,one_mul] at hz
    exact pt_cut c m hq hz
  | succ n ih =>
    have d := v.intact _ hz
    rw [v.lower n z] at d
    have e := ih _ d
    rw [map_add,map_mul,map_mul,map_mul,pt_r q h w,zero_mul,add_zero,map_natCast] at e
    have nz : ((n+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    exact (mul_eq_zero.mp e).resolve_left (mul_ne_zero nz v.slope)

theorem Tangent.annihilates (v : Tangent c) (m : Marks q k h w)
    (hq : IsPrimitiveRoot q 22) (z : Poly) (hz : intoAfter c z = 0) : pt q h w z = 0 := by
  obtain ⟨n,hn⟩ := (cleared (rho c) (intoBefore c z)).mp hz
  have raw : vr^n*z ∈ relationIdeal c := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change intoBefore c (vr^n*z) = 0
    rw [map_mul,map_pow]
    exact hn
  have h := clear_raw c m _ raw
  rw [mul_left_comm] at h
  have e := v.zero_at m hq n (lp q k w c.L*z) h
  rw [map_mul] at e
  exact (mul_eq_zero.mp e).resolve_left (pt_weight c m)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Transfer
end
