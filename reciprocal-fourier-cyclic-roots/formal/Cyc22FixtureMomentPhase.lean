module

public import Cyc22FixtureMomentWindow

public section

/- At arbitrary majority bits b,e the forward relation differs from
the signed one by invertible row and column factors, not a change
to the ordered input labels. -/
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split renaming digit → bit

noncomputable section
namespace Cyc22.Eleven.Fixture.Transport.Cover.Moment
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

variable {K : Type} [Field K] [CharZero K] {q W : K}

omit [CharZero K] in
theorem wave_mul (hw : IsPrimitiveRoot W 11) (i j : F) :
    wave (wave W i) j = wave W (i*j) := by
  unfold wave
  rw [ZMod.val_mul,Cyc22.Eleven.Fixture.Transport.periodic hw.pow_eq_one,pow_mul]

theorem wave_live (hw : IsPrimitiveRoot W 11) (i : F) : wave W i ≠ 0 := by
  intro h
  have t := wave_add hw i (-i)
  rw [add_neg_cancel,wave_zero,h,zero_mul] at t
  exact one_ne_zero t

omit [CharZero K] in
theorem wave_primitive (hw : IsPrimitiveRoot W 11) {u : F} (hu : u≠0) :
    IsPrimitiveRoot (wave W u) 11 := by
  have back : (wave W u)^(u⁻¹).val = W := by
    change wave (wave W u) (u⁻¹) = W
    rw [wave_mul hw,mul_inv_cancel₀ hu,wave,show (1:F).val=1 by decide,pow_one]
  have power : (wave W u)^11 = 1 := by
    rw [wave,← pow_mul,Nat.mul_comm,pow_mul,hw.pow_eq_one,one_pow]
  refine IsPrimitiveRoot.mk_of_lt _ (by decide) power ?_
  intro k hk lt bad
  have same : W^k = W^0 := by
    calc
      _ = ((wave W u)^(u⁻¹).val)^k := by rw [back]
      _ = _ := by
        rw [← pow_mul,Nat.mul_comm (u⁻¹).val k,pow_mul,bad,one_pow,pow_zero]
  have small := hw.pow_inj lt (by decide : 0<11) same
  omega

/-- Sign negative precisely when both parity flags are true. -/
def sign (K : Type) [Field K] (b e : Bool) : K :=
  if b then (if e then -1 else 1) else 1

theorem sign_live (b e : Bool) : sign K b e ≠ 0 := by
  cases b <;> cases e <;> simp [sign]

omit [CharZero K] in
theorem sign_flip (b e : Bool) :
    sign K (!b) e = sign K b e * sign K true e := by
  cases b <;> cases e <;> simp [sign]

omit [CharZero K] in
theorem twin_sign (e : Bool) : sign K true (!e) = -sign K true e := by
  cases e <;> simp [sign]

omit [CharZero K] in
theorem entry (hq : IsPrimitiveRoot q 22) (b e : Bool) (x y : F) :
    q^((place b x).val*(place e y).val) = sign K b e * wave (-q) (x*y) := by
  let k := (place b x).val*(place e y).val
  have bitKey : k%2 = (bit b * bit e)%2 := by
    unfold k
    rw [Nat.mul_mod _ _ 2,(place_back b x).1,(place_back e y).1]
  have key : (x*y).val = k%11 := by
    have rem : ∀ i j : G, (residue i*residue j).val=(i.val*j.val)%11 := by decide
    have v := rem (place b x) (place e y)
    rw [(place_back b x).2,(place_back e y).2] at v
    exact v
  have hsign : (-1:K)^k = sign K b e := by
    have htwo : (-1:K)^2 = 1 := by ring
    rw [← Cyc22.Eleven.Fixture.Transport.periodic htwo k,bitKey]
    cases b <;> cases e <;> norm_num [bit,sign]
  rw [wave,key,Cyc22.Eleven.Fixture.Transport.periodic (negative11 hq).pow_eq_one,
    ← hsign,← mul_pow,
    neg_one_mul,neg_neg]

/-- Wave of the negated root at a negated displacement. -/
def root (q : K) (d : F) : K := wave (-q) (-d)

omit [CharZero K] in
theorem root_ok (hq : IsPrimitiveRoot q 22) {d : F} (hd : d ≠ 0) :
    IsPrimitiveRoot (root q d) 11 :=
  wave_primitive (negative11 hq) (neg_ne_zero.mpr hd)

omit [CharZero K] in
theorem strip_phase (hq : IsPrimitiveRoot q 22) (r d c x j : F) :
    wave (-q) ((x+r)*line d c j) =
      wave (-q) (x*c)*wave (root q d) (-(x*j))*wave (-q) (r*line d c j) := by
  have hw := negative11 hq
  have t : (x+r)*line d c j = (x*c+(-d)*(-(x*j))) + r*line d c j := by
    unfold line
    ring
  rw [t,wave_add hw,wave_add hw,root,wave_mul hw]

end Cyc22.Eleven.Fixture.Transport.Cover.Moment
end
