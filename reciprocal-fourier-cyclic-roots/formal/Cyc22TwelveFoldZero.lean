module

public import Cyc22TwelveFoldOff
public import Cyc22TwelveFoldForce
public import Cyc22TwelveAgree

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

namespace Fold

/-- First difference of the quadratic character digits. -/
@[expose] def diff (x : K) : ℤ := digit x - digit (x-1)

theorem zero_wave (q : C22ProjectiveRoot) {S : Finset K} {h k : K}
    (hS : S.card = 4) (h0 : h ≠ 0) (k0 : k ≠ 0) (hk : h ≠ k) :
    waves q S h k 0 ↔ S = agree := by
  constructor
  · rintro ⟨d,e,H⟩
    have hd (x : K) (hx : x ∈ S) :
        algebraMap ℚ ℂ (diff x : ℚ) = d * phase q ((-h)*x) + e * phase q ((-k)*x) := by
      rw [diff,Int.cast_sub,map_sub,digit_complex,digit_complex,
        show -h*x = -(x*h) by ring,show -k*x = -(x*k) by ring]
      simpa only [mul_zero,neg_zero,phase_zero,one_mul] using H x hx
    have hz : ∀ x ∈ S, (diff x : K) = 0 := by
      refine force (m:=fun x => (diff x : K)) hS (neg_ne_zero.mpr h0)
        (neg_ne_zero.mpr k0) (mt neg_inj.mp hk) ?_
      intro x hx y hy z hz T
      exact project q diff (-h) (-k) x y z
        (determinant q (fun i => algebraMap ℚ ℂ (diff i : ℚ))
          (-h) (-k) x y z (hd x hx) (hd y hy) (hd z hz)) T
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [agree_size,hS])
    intro x hx
    have hh := hz x hx
    rw [diff,Int.cast_sub,digit_reduce,digit_reduce] at hh
    exact agree_mem.mpr (sub_eq_zero.mp hh)
  · rintro rfl
    refine ⟨0,0,fun x hx => ?_⟩
    have hc : chi x = chi (x-1) := congrArg up (agree_mem.mp hx)
    simp only [mul_zero,neg_zero,phase_zero,one_mul,hc,sub_self,zero_mul,add_zero]

/-- A branch solution iff the physical majority omissions are the actual
    four agreement sites and the selected columns carry the centred sign. -/
theorem physical_agreement (q : C22ProjectiveRoot) (p : Masks) :
    p ∈ branch q 7 1 ↔ Fits p ∧
      ∃ (r : RowFrame p.1) (c : ColumnFrame p.2),
        pattern (c.left r.w) (c.right r.w) (c.bias r.w) 0 ∧
        r.omissions = agree := by
  rw [physical_zero_centre]
  apply and_congr_right
  intro _
  apply exists_congr
  intro r
  apply exists_congr
  intro c
  obtain ⟨h0,k0,hk⟩ := c.separated r.unit
  rw [zero_wave q r.omitted_size h0 k0 hk]

end Fold

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
