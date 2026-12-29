module

public import Cyc22TwelveHoles
public import Mathlib.Data.Finset.Card

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

theorem two_columns {q : C22ProjectiveRoot} {C : Finset K} {h k : K}
    (hC : 1 < C.card) (hk : h ≠ k) {d e : ℂ}
    (hs : ∀ x ∈ C, d * phase q (-(x*h)) + e * phase q (-(x*k)) = 0) :
    d = 0 ∧ e = 0 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have he : ∀ x ∈ C, d * phase q (x*(k-h)) + e = 0 := by
    intro x hx
    have ha := congrArg (fun y : ℂ => y * phase q (x*k)) (hs x hx)
    change (d * phase q (-(x*h)) + e * phase q (-(x*k))) * phase q (x*k) =
      0 * phase q (x*k) at ha
    rw [add_mul, mul_assoc, mul_assoc e, ← phase_add, ← phase_add,
      neg_add_cancel, phase_zero, mul_one, zero_mul,
      show -(x*h) + x*k = x*(k-h) by ring] at ha
    exact ha
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hC
  have hd : d = 0 := by
    by_contra hn
    have hh := add_right_cancel ((he x hx).trans (he y hy).symm)
    have hat := phase_inj q (mul_left_cancel₀ hn hh)
    exact hxy (mul_right_cancel₀ (sub_ne_zero.mpr hk.symm) hat)
  exact ⟨hd, by simpa [hd] using he x hx⟩

theorem no_blank {q : C22ProjectiveRoot} {C : Finset K} {h k : K}
    (hC : 1 < C.card) (hk : h ≠ k) {f : K → ℂ} (hf : ∀ x ∈ C, f x = 0)
    (hs : ∀ v, v ≠ h → v ≠ k → signal q f v = 0) :
    f = 0 := by
  have he := fill_unique (g := fun _ => 0) (G := signal q f) hk hs
  have hsum : ∀ x, 11 * f x =
      signal q f h * phase q (-(x*h)) + signal q f k * phase q (-(x*k)) := by
    intro x
    have hz := (inverse_left q f x).symm
    rw [he, dual_fill] at hz
    have hb : dual q (fun _ => 0) x = 0 := by simp [dual]
    rw [hb] at hz
    exact hz.trans (by ring)
  have hz : signal q f h = 0 ∧ signal q f k = 0 := by
    apply two_columns (q := q) hC hk
    intro x hx
    rw [← hsum x, hf x hx, mul_zero]
  funext x
  have ht := hsum x
  rw [hz.1,hz.2,zero_mul,zero_mul,zero_add] at ht
  exact (mul_eq_zero.mp ht).resolve_left (by norm_num)

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
