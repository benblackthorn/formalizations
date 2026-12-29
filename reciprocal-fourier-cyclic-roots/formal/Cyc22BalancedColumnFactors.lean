module

import Cyc22SixColumnHigh
public import Cyc22BalancedSeventh

/-!
# Determine the common column multiplier and factor the two price polynomials
-/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
  renaming mount_card → band_size

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
  renaming mount → band

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixColumns
  renaming mod11 → eleven

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open SevenOne.Balanced

/-- The sign is fixed by t, not by a choice of square root of p. -/
theorem column_multiplier {p t : F} (hp : p ≠ 0) (ht : t^2 = 4*p^3) :
    ∃ s : F, s ≠ 0 ∧ p = s^2 ∧ t = 2*s^3 := by
  have hn : 2*p ≠ 0 := mul_ne_zero (by decide) hp
  let s := t/(2*p)
  have he : s*(2*p) = t := div_mul_cancel₀ t hn
  have hs : p = s^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hn)
    calc
      _ = 4*p^3 := by ring
      _ = s^2*(2*p)^2 := by rw [← mul_pow,he,ht]
  refine ⟨s,?_,hs,?_⟩
  · intro hz
    exact hp (by rw [hs,hz]; ring)
  · calc
      _ = s*(2*p) := he.symm
      _ = _ := by rw [hs]; ring

/-- Pointwise membership follows from the three explicit linear factors.
No table of possible short-label sets is needed. -/
theorem short_member {x s : F} (hx : x^3+s^2*x-2*s^3 = 0) : x ∈ band 0 s tri := by
  have e : (x-s)*(x-4*s)*(x+5*s) = 0 := by
    calc
      _ = (x^3+s^2*x-2*s^3) + 11*(2*s^3-2*s^2*x) := by ring
      _ = 0 := by rw [hx,eleven]; ring
  rw [mul_eq_zero,mul_eq_zero] at e
  rcases e with (h | h) | h
  · exact band_mem.mpr ⟨1,by decide, by rw [sub_eq_zero.mp h]; ring⟩
  · exact band_mem.mpr ⟨4,by decide, by rw [sub_eq_zero.mp h]; ring⟩
  · refine band_mem.mpr ⟨-5,by decide,?_⟩
    calc
      _ = x-(x+5*s) := by ring
      _ = _ := by rw [h,sub_zero]

theorem wide_layers (s : F) :
    band 0 s wide = band 0 s tri ∪ band 0 (-2*s) tri := by
  have hd : wide = tri ∪ band 0 (-2) tri := by decide
  have hu : band 0 s (tri ∪ band 0 (-2) tri) =
      band 0 s tri ∪ band 0 s (band 0 (-2) tri) := by
    unfold band
    rw [Finset.image_union]
  rw [hd,hu,combine,mul_zero,add_zero,mul_comm s (-2)]

variable {P : Panel} {h : Tab} {t : F}

theorem Located.factor (g : Located P h) (u : Short P (model h).p t) (x : F) :
    (model h).val x =
      (x^3+(model h).p*x-t)*(x^3+4*(model h).p*x+8*t) := by
  obtain ⟨ha,hb⟩ := g.fifth u
  obtain ⟨ht,hc⟩ := g.seventh u
  calc
    _ = (x^3+(model h).p*x-t)*(x^3+4*(model h).p*x+8*t) +
        57*(t^2-4*(model h).p^3) + 11*(13*(model h).p^3) := by
          rw [Long.val,model_constant g.lift,ha,hb,hc]
          ring
    _ = _ := by rw [ht,eleven]; ring

/-- The short triple has now been shown to lie inside the long layer,
rather than having been assumed to do so at the outset. -/
theorem Located.columns (g : Located P h) (u : Short P (model h).p t) :
    ∃ s : F, s ≠ 0 ∧ P.C = band 0 s wide ∧ P.D = band 0 s tri := by
  obtain ⟨s,hs,hp,ht⟩ := column_multiplier (Short.nonzero u) (g.seventh u).1
  refine ⟨s,hs,?_,?_⟩
  · apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have e := model_root g.lift x hx
      rw [g.factor u,hp,ht,mul_eq_zero] at e
      rw [wide_layers,Finset.mem_union]
      rcases e with he | he
      · exact Or.inl (short_member he)
      · right
        apply short_member
        calc
          _ = x^3+4*s^2*x+8*(2*s^3) := by ring
          _ = _ := he
    · rw [band_size _ _ hs,P.nc]; decide
  · apply Finset.eq_of_subset_of_card_le
    · intro x hx
      apply short_member
      rw [← hp,← ht,u x hx,sub_self]
    · rw [band_size _ _ hs,P.nd]; decide

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
