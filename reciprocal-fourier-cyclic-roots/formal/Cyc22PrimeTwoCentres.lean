module

public import Cyc22PrimeSignFibre
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.Field.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.C22PrimeNewton

open scoped BigOperators
open Legendre.Kary.Signed.C2pNewton

noncomputable section

attribute [local instance] primeFact

/-- Fifth powers of the argument and its predecessor. -/
@[expose] def fifthPair (u : F) : F × F := (u^5,(u-1)^5)

/-- Residues with matching fifth powers at both consecutive positions. -/
@[expose] def fifthBox (u : F) : Finset F :=
  Finset.univ.filter fun i => fifthPair i = fifthPair u

/-- Eleven fibres on 𝔽₁₁; no choice of physical mask. -/
theorem box_size : ∀ u : F, (fifthBox u).card ≤ 3 := by decide

theorem common_fifth {S : Finset F} {y z : F} (hyz : y ≠ z)
    (ha : ∀ x ∈ S, ∀ r ∈ S, (y-x)^5 = (y-r)^5)
    (hb : ∀ x ∈ S, ∀ r ∈ S, (z-x)^5 = (z-r)^5) :
    S.card ≤ 3 := by
  by_cases hs : S.Nonempty
  · obtain ⟨r,hr⟩ := hs
    let f (x : F) := (y-x)/(y-z)
    have hd : y-z ≠ 0 := sub_ne_zero.mpr hyz
    have hi : Function.Injective f := by
      intro i j h
      have hc := congrArg (fun k => k * (y-z)) h
      simp only [f,div_mul_cancel₀ _ hd] at hc
      simpa only [sub_sub_cancel] using congrArg (fun k => y-k) hc
    have hf (x : F) : f x - 1 = (z-x)/(y-z) := by
      unfold f
      rw [← div_self hd,← sub_div,show y-x-(y-z) = z-x by ring]
    have he : S.image f ⊆ fifthBox (f r) := by
      intro i hi'
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,Prod.ext ?_ ?_⟩
      · change (f x)^5 = (f r)^5
        rw [show f x = (y-x)/(y-z) from rfl,show f r = (y-r)/(y-z) from rfl,
          div_pow,div_pow,ha x hx r hr]
      · change (f x - 1)^5 = (f r - 1)^5
        rw [hf,hf,div_pow,div_pow,hb x hx r hr]
    have h := (Finset.card_le_card he).trans (box_size (f r))
    rwa [Finset.card_image_of_injective S hi] at h
  · have hc : ¬ 0 < S.card := fun h => hs (Finset.card_pos.mp h)
    omega

theorem two_centres {w : ℂ} (hw : IsPrimitiveRoot w 11)
    {P N : Finset F} (b : BalancedSigns P N) {S : Finset F} {y z : F} (hyz : y ≠ z)
    (ha : ∀ x ∈ S, ∀ r ∈ S, spectrum w P N (y-x) = spectrum w P N (y-r))
    (hb : ∀ x ∈ S, ∀ r ∈ S, spectrum w P N (z-x) = spectrum w P N (z-r)) :
    S.card ≤ 3 :=
  common_fifth hyz (fun x hx r hr => sign_fibre hw b (ha x hx r hr))
    (fun x hx r hr => sign_fibre hw b (hb x hx r hr))

end

end Legendre.Kary.Signed.C22PrimeNewton
