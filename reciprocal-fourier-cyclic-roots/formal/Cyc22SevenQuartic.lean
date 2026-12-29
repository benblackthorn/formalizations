module

public import Cyc22PrimeField
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.FieldTheory.Finite.Basic

/-!
# Four omitted residues do not lie on a quartic line

The field has order eleven. Reducing Frobenius against a hypothetical quartic
line leaves a cubic with an impossible coefficient pattern. No subset search.
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Ordered minor with columns 1, x, x⁴ and rows u, v, w. -/
@[expose] def quarticMinor (u v w : ZMod 11) : ZMod 11 :=
  (v - u) * (w ^ 4 - u ^ 4) - (w - u) * (v ^ 4 - u ^ 4)

private theorem pick {s : Finset (ZMod 11)} {n : ℕ} (hs : s.card = n + 1) :
    ∃ x ∈ s, (s.erase x).card = n := by
  have hs' : 0 < s.card := by rw [hs]; exact Nat.succ_pos n
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hs'
  exact ⟨x, hx, by rw [Finset.card_erase_of_mem hx, hs, Nat.add_sub_cancel]⟩

private theorem cubic_coefficients (a b c d : ZMod 11) (s : Finset (ZMod 11))
    (hs : s.card = 4) (hp : ∀ x ∈ s, a*x^3 + b*x^2 + c*x + d = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have first (x y : ZMod 11) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y) :
      a*(x^2 + x*y + y^2) + b*(x + y) + c = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hxy)
    calc
      _ = (a*x^3 + b*x^2 + c*x + d) - (a*y^3 + b*y^2 + c*y + d) := by ring
      _ = _ := by rw [hp x hx, hp y hy, sub_zero, mul_zero]
  obtain ⟨x, hx, h₃⟩ := pick (n := 3) hs
  obtain ⟨y, hy, h₂⟩ := pick (n := 2) h₃
  obtain ⟨z, hz, h₁⟩ := pick (n := 1) h₂
  obtain ⟨w, hw, _⟩ := pick (n := 0) h₁
  obtain ⟨hyx, hys⟩ := Finset.mem_erase.mp hy
  have second (t : ZMod 11) (ht : t ∈ (s.erase x).erase y) :
      a*(x + y + t) + b = 0 := by
    obtain ⟨hty, htxs⟩ := Finset.mem_erase.mp ht
    obtain ⟨htx, hts⟩ := Finset.mem_erase.mp htxs
    apply mul_left_cancel₀ (sub_ne_zero.mpr hty)
    calc
      _ = (a*(x^2 + x*t + t^2) + b*(x + t) + c) -
          (a*(x^2 + x*y + y^2) + b*(x + y) + c) := by ring
      _ = _ := by
        rw [first x t hx hts htx.symm, first x y hx hys hyx.symm, sub_zero, mul_zero]
  obtain ⟨hwz, hwy⟩ := Finset.mem_erase.mp hw
  have ha : a = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hwz)
    calc
      _ = (a*(x + y + w) + b) - (a*(x + y + z) + b) := by ring
      _ = _ := by rw [second w hwy, second z hz, sub_zero, mul_zero]
  have hb : b = 0 := by simpa only [ha, zero_mul, zero_add] using second z hz
  exact ⟨ha, hb, by simpa only [ha, hb, zero_mul, zero_add] using first x y hx hys hyx.symm⟩

private theorem no_line (s : Finset (ZMod 11)) (hs : s.card = 4)
    (a b : ZMod 11) (h : ∀ u ∈ s, u^4 = a*u + b) : False := by
  have rem (u : ZMod 11) (hu : u ∈ s) :
      b^2*u^3 + a^3*u^2 + (3*a^2*b - 1)*u + 2*a*b^2 = 0 := by
    have frob : u^11 = u := by
      simpa only [ZMod.card] using FiniteField.pow_card u
    calc
      _ = a^2*(u*(a*u + b)) + 2*a*b*(a*u + b) + b^2*u^3 - u := by ring
      _ = a^2*(u*u^4) + 2*a*b*u^4 + b^2*u^3 - u := by rw [h u hu]
      _ = (a*u + b)^2*u^3 - u := by ring
      _ = u^11 - u := by rw [← h u hu]; ring
      _ = 0 := sub_eq_zero.mpr frob
  obtain ⟨hb, _, hc⟩ :=
    cubic_coefficients (b^2) (a^3) (3*a^2*b - 1) (2*a*b^2) s hs rem
  have hb' : b = 0 := by
    rw [sq] at hb
    exact (mul_eq_zero.mp hb).elim id id
  exact (show (-1 : ZMod 11) ≠ 0 by decide) (by simp [hb'] at hc)

/-- On four distinct residues at least one ordered triple has nonzero minor. -/
theorem quartic_witness (s : Finset (ZMod 11)) (hs : s.card = 4) :
    ∃ u ∈ s, ∃ v ∈ s, ∃ w ∈ s, quarticMinor u v w ≠ 0 := by
  obtain ⟨u, hu, h₃⟩ := pick (n := 3) hs
  obtain ⟨v, hv, _⟩ := pick (n := 2) h₃
  obtain ⟨hvu, hvs⟩ := Finset.mem_erase.mp hv
  by_contra h
  let a := (v^4 - u^4) / (v - u)
  apply no_line s hs a (u^4 - a*u)
  intro w hw
  have hm : quarticMinor u v w = 0 := by
    by_contra hne
    exact h ⟨u, hu, v, hvs, w, hw, hne⟩
  have ht : w^4 - u^4 = ((w - u) * (v^4 - u^4)) / (v - u) := by
    apply (eq_div_iff (sub_ne_zero.mpr hvu)).2
    rw [mul_comm]
    exact sub_eq_zero.mp hm
  calc
    _ = (w^4 - u^4) + u^4 := by ring
    _ = _ := by rw [ht]; unfold a; simp only [div_eq_mul_inv]; ring

/-- The four missing frequencies have their physical orientation d(y−x).
No condition on whether the singleton y is in the majority is used. -/
theorem omitted_quartic (M : Finset (ZMod 11)) (hM : M.card = 7)
    (y d : ZMod 11) (hd : d ≠ 0) :
    ∃ x ∉ M, ∃ z ∉ M, ∃ t ∉ M,
      quarticMinor (d*(y-x)) (d*(y-z)) (d*(y-t)) ≠ 0 := by
  let L : ZMod 11 → ZMod 11 := fun x => d*(y-x)
  let s := (Finset.univ \ M).image L
  have hL : Function.Injective L := by
    intro x z e
    have h : y - x = y - z := mul_left_cancel₀ hd e
    calc
      x = y - (y - x) := by ring
      _ = y - (y - z) := congrArg (fun a => y - a) h
      _ = z := by ring
  have hs : s.card = 4 := by
    unfold s
    rw [Finset.card_image_of_injective _ hL,
      Finset.card_sdiff_of_subset (Finset.subset_univ M), Finset.card_univ, ZMod.card, hM]
  obtain ⟨u, hu, v, hv, w, hw, hne⟩ := quartic_witness s hs
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
  exact ⟨x, (Finset.mem_sdiff.mp hx).2, z, (Finset.mem_sdiff.mp hz).2,
    t, (Finset.mem_sdiff.mp ht).2, hne⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
