module

public import Cyc22SixPowerMotion

/-! Exactly one square changes; the five common nonsquares are fixed. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixPower

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

variable {V : Shore} {z l : F} {β δ : Fin 2}

theorem onto_coordinate (hl : l ≠ 0) (z x : F) : ∃ r : F, x = z + l*r := by
  refine ⟨(x-z)/l, ?_⟩
  rw [mul_comm l, div_mul_cancel₀ _ hl]
  ring

theorem same_coordinate (hl : l ≠ 0) (z u v : F) :
    z + l*u = z + l*v ↔ u = v :=
  ⟨fun h => mul_left_cancel₀ hl (add_left_cancel h), fun h => by rw [h]⟩

theorem nonresidues_fixed (hl : l ≠ 0)
    (h : ∀ r : F, z + l*r ∈ keys V β ↔ r^5 = -1) :
    keys (rotated V z) β = keys V β := by
  ext x
  obtain ⟨r, rfl⟩ := onto_coordinate hl z x
  have ht : 3 * (4 * r) = r := by
    rw [← mul_assoc, show (3 : F) * 4 = 1 by decide, one_mul]
  have hq := rotated_key V β z l (4 * r)
  rw [ht, h, mul_pow, show (4 : F)^5 = 1 by decide, one_mul] at hq
  exact hq.trans (h r).symm

theorem puncture_moved (r : F)
    (h : ∀ t : F, z + l*t ∈ keys V δ ↔ t^5 = 1 ∧ t ≠ -2) :
    z + l*r ∈ keys (rotated V z) δ ↔ r^5 = 1 ∧ r ≠ -6 := by
  have ht : 3 * (4 * r) = r := by
    rw [← mul_assoc, show (3 : F) * 4 = 1 by decide, one_mul]
  have hp : 4*r = -2 ↔ r = -6 := by
    constructor
    · intro he
      exact ht.symm.trans (by rw [he]; decide)
    · rintro rfl
      decide
  have hq := rotated_key V δ z l (4 * r)
  rw [ht, h, mul_pow, show (4 : F)^5 = 1 by decide, one_mul, ne_eq, hp] at hq
  exact hq

theorem side_totals (h : β.val + δ.val = 1) (V : Shore) :
    (keys V β).card + (keys V δ).card = V.card := by
  have he : (β = 0 ∧ δ = 1) ∨ (β = 1 ∧ δ = 0) := by omega
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key_total V
  · rw [add_comm, key_total]

theorem widths (h : β.val + δ.val = 1) (hl : l ≠ 0) (hn : V.card = 9)
    (hc : ∀ r : F, z + l*r ∈ keys V β ↔ r^5 = -1)
    (hd : ∀ r : F, z + l*r ∈ keys V δ ↔ r^5 = 1 ∧ r ≠ -2) :
    (keys V β).card = 5 ∧ (keys V δ).card = 4 := by
  let f := fun x : F => 2*z - x
  have hf : Function.Injective f := by
    intro x y he
    have hv := congrArg f he
    change 2*z - (2*z-x) = 2*z - (2*z-y) at hv
    simpa only [sub_sub_cancel] using hv
  have mx : (keys V β).image f = insert (z + l*(-2)) (keys V δ) := by
    ext x
    have rev : x ∈ (keys V β).image f ↔ f x ∈ keys V β := by
      have he : ∀ y, f (f y) = y := by intro y; unfold f; ring
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        rwa [he]
      · intro hx
        exact Finset.mem_image.mpr ⟨f x, hx, he x⟩
    rw [rev]
    obtain ⟨r, rfl⟩ := onto_coordinate hl z x
    have ref : f (z + l*r) = z + l*(-r) := by unfold f; ring
    rw [ref, hc, show (-r)^5 = -(r^5) by ring, neg_inj, Finset.mem_insert,
      same_coordinate hl, hd]
    by_cases he : r = -2
    · subst r
      decide
    · simp [he]
  have absent : z + l*(-2) ∉ keys V δ := fun t => ((hd _).mp t).2 rfl
  have hw := congrArg Finset.card mx
  rw [Finset.card_image_of_injective _ hf] at hw
  rw [Finset.card_insert_of_notMem absent] at hw
  have ht := side_totals h V
  omega

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixPower
