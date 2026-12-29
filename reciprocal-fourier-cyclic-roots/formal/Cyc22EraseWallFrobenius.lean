module

public import Cyc22TinyTwoMask
public import Cyc22TinyTwoSigns

public section

open scoped BigOperators

/- The characteristic-two gate is read at every nonzero key.
   It is enough to have opposite mask values away from key zero. -/
noncomputable section
namespace Cyc22Tiny11.Orbit
open scoped Classical

variable {K : Type} [Field K] (P : Place K)

private theorem square_gate (p : F → Bool) (u : F) (S : Finset F) :
    (∑ a ∈ S, if p a then power P.z (u*a) else 0)^2 =
    ∑ a ∈ S, if p a then power P.z ((u+u)*a) else 0 := by
  have rule (x y : K) : (x+y)^2 = x^2 + y^2 := by
    rw [add_sq,P.two,zero_mul,zero_mul,add_zero]
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S fresh ih =>
    rw [Finset.sum_insert fresh,Finset.sum_insert fresh,rule,ih]
    cases h : p a <;> simp [add_mul,plus P.z P.period,pow_two]

theorem gate_nonzero {p : F → Bool} (split : TwoHits.SplitMask p)
    {u : F} (nu : u ≠ 0) :
    (∑ a : F, if p a then power P.z (u*a) else 0) ≠ 0 := by
  have facts : ∀ t : F, t ≠ 0 →
      t+t ≠ 0 ∧ (t+t)+(t+t) ≠ 0 ∧ t ≠ t+t ∧ (t+t)+(t+t) ≠ t+t ∧
      t ≠ (t+t)+(t+t) ∧ t^5 ≠ (t+t)^5 := by decide
  obtain ⟨nv,nw,uv,wv,uw,no⟩ := facts u nu
  intro zero
  have twice_zero (x : F) (h : TwoHits.value P.z p x = 0) :
      TwoHits.value P.z p (x+x) = 0 := by
    change (∑ a : F, if p a then power P.z (x*a) else 0) = 0 at h
    change (∑ a : F, if p a then power P.z ((x+x)*a) else 0) = 0
    rw [← square_gate P p x Finset.univ,h]
    simp
  have x : TwoHits.value P.z p u = 0 := zero
  have y := twice_zero u x
  have z := twice_zero (u+u) y
  have one := TwoHits.same_mask P nu nv (x.trans y.symm)
  have two := TwoHits.same_mask P nw nv (z.trans y.symm)
  exact no (TwoHits.key_signs split nu nv nw uv wv uw one two).1

end Cyc22Tiny11.Orbit
end
