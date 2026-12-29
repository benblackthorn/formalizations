module

public import Cyc22EraseFourPairOrder

public section

noncomputable section
namespace Cyc22Tiny11.Orbit.PairGate
open scoped BigOperators Classical
open TwoHits

variable {K : Type} [Field K] {p : F → Bool} {V : Layers} {s t l m : F}
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

theorem rectangle (P : Place K) (split : SplitMask p)
    {a b c d : F} (na : a ≠ 0) (nb : b ≠ 0) (nc : c ≠ 0) (nd : d ≠ 0)
    (ac : a ≠ c) (ad : a ≠ d) (cross : a+b = c+d)
    (eq : value P.z p a * value P.z p b = value P.z p c * value P.z p d) :
    (value P.z p 1)^33 = 1 := by
  let v := c/a
  let w := d/a
  have vc : v*a = c := div_mul_cancel₀ _ na
  have wd : w*a = d := div_mul_cancel₀ _ na
  have vb : (v+w-1)*a = b := by
    rw [sub_mul,add_mul,vc,wd,one_mul,← cross,add_comm a b,add_sub_cancel_right]
  have nz {x y : F} (h : x*a=y) (n : y ≠ 0) : x ≠ 0 := by
    intro z
    rw [z,zero_mul] at h
    exact n h.symm
  have other {x y : F} (h : x*a=y) (n : a ≠ y) : x ≠ 1 := by
    intro z
    rw [z,one_mul] at h
    exact n h
  have nv := nz vc nc
  have nw := nz wd nd
  have nu := nz vb nb
  have diff := separated v w nv nw (other vc ac) (other wd ad) nu
  have order : (value P.z p a)^33 = 1 := by
    refine ban (period P split na) ?_ diff
    rw [pow_add,pow_one,pow_add,← scale P p a nu,← scale P p a nv,
      ← scale P p a nw,vb,vc,wd]
    exact eq
  have h := scale P p a (inv_ne_zero na)
  rw [inv_mul_cancel₀ na] at h
  rw [h,← pow_mul,Nat.mul_comm,pow_mul,order,one_pow]

theorem determinant_order (P : Place K) (split : SplitMask p)
    (mark : Marks V s t l m)
    (eq : value P.z p (s-l) * value P.z p (t-m) =
      value P.z p (t-l) * value P.z p (s-m)) : (value P.z p 1)^33 = 1 := by
  have hs := ((mark.rep s).mpr (Or.inl rfl)).1
  have ht := ((mark.rep t).mpr (Or.inr rfl)).1
  refine rectangle P split (a:=s-l) (b:=t-m) (c:=t-l) (d:=s-m)
    (sub_ne_zero.mpr ?_) (sub_ne_zero.mpr ?_)
    (sub_ne_zero.mpr ?_) (sub_ne_zero.mpr ?_) ?_ ?_ (by ring) eq
  · exact fun e => mark.first.1 (e ▸ hs)
  · exact fun e => mark.last.1 (e ▸ ht)
  · exact fun e => mark.first.1 (e ▸ ht)
  · exact fun e => mark.last.1 (e ▸ hs)
  · intro e
    apply mark.diff
    calc
      s = s-l+l := (sub_add_cancel s l).symm
      _ = t := by rw [e, sub_add_cancel]
  · intro e
    apply mark.apart
    calc
      l = s-(s-l) := by ring
      _ = m := by rw [e]; ring

end Cyc22Tiny11.Orbit.PairGate
end
