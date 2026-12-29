module

public import Cyc22SevenMoments
import Mathlib.FieldTheory.Finite.Basic

/-!
# Three exact transform classes of the signed fifth powers

Push integer coefficients along r ↦ ru. This includes the collapsed site u=0.
Equal price at the actual primitive root is equivalent to equality of fifth powers.
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open CentralFold
attribute [local instance] primeFact

/-- At a nonzero residue the fifth power is either +1 or −1. -/
theorem fifth_sign (r : F) (hr : r ≠ 0) : r^5 = 1 ∨ r^5 = -1 := by
  have hf : r^11 = r := by simpa only [ZMod.card] using FiniteField.pow_card r
  have hz : (r^5 - 1) * (r^5 - -1) = 0 := by
    apply mul_left_cancel₀ hr
    calc
      _ = r^11 - r := by ring
      _ = _ := by rw [hf, sub_self, mul_zero]
  exact (mul_eq_zero.mp hz).imp sub_eq_zero.mp sub_eq_zero.mp

/-- Signed integer representative of r⁵; this is not the representative in 0,…,10. -/
@[expose] def ink (r : F) : ℤ := if r^5 = 0 then 0 else if r^5 = 1 then 1 else -1

/-- The residue of the signed integer is the actual fifth power. -/
theorem ink_cast (r : F) : (ink r : F) = r^5 := by
  by_cases hr : r = 0
  · subst r
    simp [ink]
  rcases fifth_sign r hr with hp | hp
  · simp [ink, hp]
  · simp [ink, hp, show (-1 : F) ≠ 1 by decide]

/-- Aggregate charges at their physical exponents, including collisions. -/
@[expose] def bill (u : F) : CoeffRow := ∑ r : F, coin (r*u) (ink r)

/-- Positive transform of the signed character. -/
@[expose] noncomputable def classPrice (q : C22ProjectiveRoot) (u : F) : ℂ :=
  ∑ r : F, (ink r : ℂ) * capWave q (r*u)

private theorem bill_mass (u : F) : massAt (bill u) = ∑ r : F, ink r := by
  change pairWith (fun _ : F => (1 : ℤ)) (bill u) = _
  simp [bill, map_sum, coin_read]

private theorem bill_price (q : C22ProjectiveRoot) (u : F) :
    priceAt q 1 (bill u) = classPrice q u := by
  change pairWith (fun i : F => capWave q (1*i)) (bill u) = _
  simp only [bill, map_sum, coin_read, one_mul, classPrice]

private theorem bill_site (u : F) (hu : u ≠ 0) (i : F) : bill u i = ink (i/u) := by
  rw [bill, Finset.sum_apply, Finset.sum_eq_single (i/u)]
  · rw [coin, div_mul_cancel₀ i hu, ite_eq_left rfl]
  · intro r _ hr
    have hne : r*u ≠ i := by intro he; exact hr ((eq_div_iff hu).mpr he)
    rw [coin, ite_eq_right hne.symm]
  · simp

private theorem bill_one (u : F) : (bill u 1 : F) = (u^5)⁻¹ := by
  by_cases hu : u = 0
  · subst u
    simp [bill, Finset.sum_apply, coin]
  rw [bill_site u hu, ink_cast, div_pow, one_pow, one_div]

private theorem bill_eq (u v : F) : bill u = bill v ↔ u^5 = v^5 := by
  constructor
  · intro he
    have h := congrArg (fun a : CoeffRow => (a 1 : F)) he
    change (bill u 1 : F) = (bill v 1 : F) at h
    rw [bill_one, bill_one] at h
    exact inv_injective h
  intro he
  by_cases hu : u = 0
  · have hv : v = 0 := by
      by_contra hn
      exact pow_ne_zero 5 hn (by rw [← he, hu]; simp)
    rw [hu, hv]
  have hv : v ≠ 0 := by
    intro h
    exact pow_ne_zero 5 hu (by rw [he, h]; simp)
  funext i
  rw [bill_site u hu, bill_site v hv]
  simp only [ink, div_pow, he]

/-- The complex transform has exactly the same equality relation as r ↦ r⁵. -/
theorem price_class_iff (q : C22ProjectiveRoot) (u v : F) :
    classPrice q u = classPrice q v ↔ u^5 = v^5 := by
  have hm : massAt (bill u) = massAt (bill v) := by rw [bill_mass, bill_mass]
  rw [← bill_price, ← bill_price, price_exact q one_ne_zero hm, bill_eq]

/-- Four missing labels force a repeated class, and the repetition cannot be zero. -/
theorem repeated_class (M : Finset F) (hM : M.card = 7) (y : F) :
    ∃ i ∉ M, ∃ j ∉ M, i ≠ j ∧ (y-i)^5 = (y-j)^5 ∧ (y-i)^5 ≠ 0 := by
  let T := Finset.univ \ M
  let p := fun i : F => (y-i)^5
  have ht : T.card = 4 := by
    rw [show T = Finset.univ \ M from rfl, Finset.card_sdiff_of_subset (Finset.subset_univ M),
      Finset.card_univ, ZMod.card, hM]
  have hsub : T.image p ⊆ ({0, 1, -1} : Finset F) := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    by_cases hi : y-i = 0
    · simp [p, hi]
    rcases fifth_sign _ hi with he | he <;> simp [p, he]
  have hn : ¬ Set.InjOn p (↑T : Set F) := by
    intro h
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_iff.mpr h, ht,
      show ({0, 1, -1} : Finset F).card = 3 by decide] at hle
    exact (by decide : ¬ (4 : ℕ) ≤ 3) hle
  by_contra h
  apply hn
  intro i hi j hj e
  by_contra hij
  have he : (y-i)^5 = (y-j)^5 := e
  have hz : (y-i)^5 ≠ 0 := by
    intro h0
    have hyi : y = i := by
      by_contra hne
      exact pow_ne_zero 5 (sub_ne_zero.mpr hne) h0
    have hyj : y = j := by
      by_contra hne
      exact pow_ne_zero 5 (sub_ne_zero.mpr hne) (he.symm.trans h0)
    exact hij (hyi.symm.trans hyj)
  exact h ⟨i, (Finset.mem_sdiff.mp hi).2, j, (Finset.mem_sdiff.mp hj).2, hij, he, hz⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
