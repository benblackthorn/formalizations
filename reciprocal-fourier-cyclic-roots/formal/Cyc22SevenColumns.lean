module

public import Cyc22SevenShape

/-!
# Actual normalized column chart from one nine-site physical projection
-/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming parity_cases → bit_cases

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- All parameters are outputs of columns_exist, not assumptions on the input child. -/
structure Columns (V : Shore) where
  /-- Site label for each normalized column residue outside the unit endpoints. -/
  col : F → Fin 22
  /-- Translation of the normalized column labels. -/
  z : F
  /-- Nonzero dilation of the normalized column labels. -/
  d : F
  hd : d ≠ 0
  label : ∀ r : F, r ≠ 1 → r ≠ -1 → c22ActualSiteResidue (col r) = z+d*r
  inside : ∀ r : F, r ≠ 1 → r ≠ -1 → col r ∈ V
  /-- Three or four live residues determining the column signs. -/
  E : Finset F
  liveE : E ⊆ live
  size : E.card = 3 ∨ E.card = 4
  /-- Common complex factor relating parity to the prescribed color sign. -/
  η : ℂ
  sign : ∀ r : F, r ≠ 1 → r ≠ -1 →
    η * (-1 : ℂ) ^ (c22ActualSiteParity (col r)).val = colourSign E r

private theorem bit_sign (t s : Fin 2) :
    (if t = 0 then (-1 : ℂ) else 1) * (-1 : ℂ)^s.val =
      if s = t then -1 else 1 := by
  rcases bit_cases t with rfl | rfl <;> rcases bit_cases s with rfl | rfl <;> simp

/-- No externally supplied normalization, missing pair or choice of minority sign. -/
theorem columns_exist (V : Shore) (hv : V.card = 9)
    (hk : (keys V 0 ∪ keys V 1).card = 9)
    (hs : ∃ t : Fin 2, (keys V t).card = 3 ∨ (keys V t).card = 4) :
    Nonempty (Columns V) := by
  obtain ⟨t, ht⟩ := hs
  obtain ⟨z, d, hd, cover⟩ := two_holes V hk
  let b := fun r : F => if z+d*r ∈ keys V 0 then (0 : Fin 2) else 1
  let c := fun r : F => c22ActualSiteAtCRT (b r) (z+d*r)
  have hc (r : F) : c22ActualSiteResidue (c r) = z+d*r := c22ActualSiteAtCRT_residue _ _
  have inn (r : F) (hp : r ≠ 1) (hm : r ≠ -1) : c r ∈ V := by
    change c22ActualSiteAtCRT (b r) (z+d*r) ∈ V
    apply mem_keys.mp
    by_cases h : z+d*r ∈ keys V 0
    · simpa only [b, ite_eq_left h] using h
    · have h' := (Finset.mem_union.mp (cover r ((live_iff r).mpr ⟨hp, hm⟩))).resolve_left h
      simpa only [b, ite_eq_right h] using h'
  have back := nine_cover V hv c z d hd (fun r _ _ => hc r) inn
  let E := live.filter (fun r => c22ActualSiteParity (c r) = t)
  have img : E.image (fun r => z+d*r) = keys V t := by
    ext v
    constructor
    · intro h
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨hl, he⟩ := Finset.mem_filter.mp hr
      obtain ⟨hp, hm⟩ := (live_iff _).mp hl
      rw [← hc, ← he, mem_keys, site_key]
      exact inn r hp hm
    · intro h
      obtain ⟨r, hp, hm, he⟩ := back _ (mem_keys.mp h)
      refine Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨(live_iff r).mpr ⟨hp, hm⟩, ?_⟩, ?_⟩
      · rw [he, c22ActualSiteAtCRT_parity]
      · rw [← hc, he, c22ActualSiteAtCRT_residue]
  have hi : Function.Injective (fun r : F => z+d*r) := by
    intro r s e
    exact mul_left_cancel₀ hd (add_left_cancel e)
  have eq := congrArg Finset.card img
  rw [Finset.card_image_of_injective _ hi] at eq
  have he : E.card = 3 ∨ E.card = 4 := by rw [eq]; exact ht
  refine ⟨⟨c, z, d, hd, fun r _ _ => hc r, inn, E, Finset.filter_subset _ _, he,
    if t = 0 then -1 else 1, ?_⟩⟩
  intro r hp hm
  have hl := (live_iff r).mpr ⟨hp, hm⟩
  simp only [bit_sign, colourSign, E, Finset.mem_filter, hl, true_and]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
