module

public import Cyc22TwelveSingleDelta
public import Cyc22TwelveSinglePhase
public import Cyc22TwelveFoldOff

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace SingleSeven

theorem sign_nonzero {a : ℂ} (ha : a = 1 ∨ a = -1) : a ≠ 0 := by
  rcases ha with rfl | rfl <;> simp

theorem no_flip (q : C22ProjectiveRoot) {C : Finset K} {s : K → ℂ}
    {t : K} {a : ℂ} (hC : C.card = 4) (ht : t ≠ 0) (ha : a = 1 ∨ a = -1)
    (hs : ∀ v, v ≠ 0 → s v = if v = t then -a * chi v else a * chi v) :
    ¬ Four q C s := by
  rintro ⟨A,B,D,hn,h⟩
  let m := a * tau q
  let f := -2*a*chi t
  have hm : m ≠ 0 := mul_ne_zero (sign_nonzero ha) (tau_ne q)
  have hf : f ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num : (-2:ℂ) ≠ 0)
    (sign_nonzero ha)) (sign_nonzero (chi_sign ht))
  have syst (x : K) (hx : x ∈ C) :
      (A*m)*chi x + (B*m)*chi (x-1) + (-D) =
        (-(A+B*phase q t)*f) * phase q ((-t)*x) := by
    have hw := h x hx
    rw [moment_flip q ht hs,moment_flip q ht hs,
      show -t*(x-1) = t+(-t)*x by ring,phase_add] at hw
    rw [← hw]
    unfold m f
    ring
  have cut := phase_kill q hC (neg_ne_zero.mpr ht) syst
  have hc := neg_eq_zero.mp ((mul_eq_zero.mp cut).resolve_right hf)
  have hp : phase q t * phase q (-t) = 1 := by
    rw [← phase_add,add_neg_cancel,phase_zero]
  have hb : B = -(A * phase q (-t)) := by
    calc
      B = (A + B * phase q t) * phase q (-t) - A * phase q (-t) := by
        rw [add_mul,mul_assoc B,hp]
        ring
      _ = _ := by rw [hc,zero_mul,zero_sub]
  have hA : A ≠ 0 := by
    intro he
    exact (hn.resolve_left (not_not.mpr he)) (by rw [hb,he,zero_mul,neg_zero])
  refine Fold.no_offset q hC (neg_ne_zero.mpr ht) (j:=0) (neg_ne_zero.mpr ht)
    (d:=D/(A*m)) (e:=0) ?_
  intro x hx
  rw [zero_mul,add_zero]
  apply (eq_div_iff (mul_ne_zero hA hm)).mpr
  have h1 := syst x hx
  rw [cut,zero_mul,hb] at h1
  calc
    _ = (A*m)*chi x + (-(A*phase q (-t))*m)*chi (x-1) + (-D) + D := by ring
    _ = _ := by rw [h1,zero_add]

end SingleSeven

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
