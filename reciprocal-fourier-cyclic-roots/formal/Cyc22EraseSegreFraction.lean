module

public import Cyc22EraseSegreGenerateAll

public section

/- Maps out of a principal restriction of the moving ring.
   Unlike lift_point, this needs no finiteness of the source. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane
open scoped BigOperators Classical

variable {R T P : Type} [CommRing R] [Algebra ℂ R] [CommRing T] [Algebra ℂ T]
variable [CommRing P] [Algebra ℂ P]

theorem open_lift {ρ : R →ₐ[ℂ] T} {d : R} (loc : Principal ρ d)
    (p : R →ₐ[ℂ] P) (v : P) (hv : v * p d = 1) :
    ∃ u : T →ₐ[ℂ] P, ∀ x, u (ρ x) = p x := by
  have clear (x : R) (hx : ρ x = 0) : p x = 0 := by
    obtain ⟨m,hm⟩ := loc.clear _ hx
    calc
      _ = (v*p d)^m * p x := by rw [hv,one_pow,one_mul]
      _ = 0 := by rw [mul_pow,mul_assoc,← map_pow,← map_mul,hm,map_zero,mul_zero]
  have cancel (n : ℕ) (a b : P) (eqn : p d ^ n * a = p d ^ n * b) : a = b := by
    have h := congrArg (fun y => v^n*y) eqn
    simpa only [← mul_assoc,← mul_pow,hv,one_pow,one_mul] using h
  let a (y : T) : R := Classical.choose (loc.denominator y)
  let n (y : T) : ℕ := Classical.choose (Classical.choose_spec (loc.denominator y))
  have repr (y : T) : ρ (a y) = ρ d ^ n y * y :=
    Classical.choose_spec (Classical.choose_spec (loc.denominator y))
  let f (y : T) : P := v ^ n y * p (a y)
  have read (y : T) (b : R) (m : ℕ) (eb : ρ b = ρ d ^ m * y) :
      p d ^ m * f y = p b := by
    have e : ρ (d^m * a y - d^(n y)*b) = 0 := by
      rw [map_sub,map_mul,map_mul,map_pow,map_pow,repr,eb,mul_left_comm,sub_self]
    have z := clear _ e
    rw [map_sub,map_mul,map_mul,map_pow,map_pow,sub_eq_zero] at z
    unfold f
    rw [mul_left_comm,z,← mul_assoc,← mul_pow,hv,one_pow,one_mul]
  have base (x : R) : f (ρ x) = p x := by
    simpa only [pow_zero,one_mul] using read (ρ x) x 0 (by rw [pow_zero,one_mul])
  let u : T →ₐ[ℂ] P :=
    { toFun := f
      map_zero' := by rw [← map_zero ρ,base,map_zero]
      map_one' := by rw [← map_one ρ,base,map_one]
      map_add' := by
        intro y z
        have e : ρ (d^(n z)*a y + d^(n y)*a z) = ρ d ^ (n y+n z) * (y+z) := by
          rw [map_add,map_mul,map_mul,map_pow,map_pow,repr,repr,pow_add]
          ring
        apply cancel (n y+n z)
        rw [read _ _ _ e,map_add,map_mul,map_mul,map_pow,map_pow,
          ← read y _ _ (repr y),← read z _ _ (repr z),pow_add]
        ring
      map_mul' := by
        intro y z
        have e : ρ (a y*a z) = ρ d ^ (n y+n z) * (y*z) := by
          rw [map_mul,repr,repr,pow_add]
          ring
        apply cancel (n y+n z)
        rw [read _ _ _ e,map_mul,← read y _ _ (repr y),← read z _ _ (repr z),pow_add]
        ring
      commutes' := by
        intro c
        rw [← ρ.commutes,base,p.commutes] }
  exact ⟨u,base⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane
end
