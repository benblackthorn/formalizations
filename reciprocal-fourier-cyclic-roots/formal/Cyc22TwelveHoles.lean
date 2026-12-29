module

public import Cyc22TwelveInversion

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

/-- Two independently correctable transform slots. Signs chosen to expose the inverse equation. -/
@[expose] def fill (g : K → ℂ) (h k : K) (d e : ℂ) (v : K) : ℂ :=
  g v - (if v = h then d else 0) - (if v = k then e else 0)

theorem fill_off {g : K → ℂ} {h k v : K} (d e : ℂ) (hv : v ≠ h) (kv : v ≠ k) :
    fill g h k d e v = g v := by
  simp [fill, hv, kv]

theorem fill_unique {g G : K → ℂ} {h k : K} (hk : h ≠ k)
    (hG : ∀ v, v ≠ h → v ≠ k → G v = g v) :
    G = fill g h k (g h - G h) (g k - G k) := by
  funext v
  by_cases vh : v = h
  · subst v
    simp [fill, hk]
  by_cases vk : v = k
  · subst v
    simp [fill, hk.symm]
  rw [fill_off _ _ vh vk, hG v vh vk]

theorem dual_fill (q : C22ProjectiveRoot) (g : K → ℂ) (h k : K) (d e : ℂ) (x : K) :
    dual q (fill g h k d e) x =
      dual q g x - d * phase q (-(x*h)) - e * phase q (-(x*k)) := by
  simp [dual, fill, sub_mul, ite_mul, Finset.sum_sub_distrib]

theorem two_holes (q : C22ProjectiveRoot) (C : Finset K) {h k : K} (hk : h ≠ k)
    (g : K → ℂ) :
    (∃ f : K → ℂ, (∀ x ∈ C, f x = 0) ∧ ∀ v, v ≠ h → v ≠ k → signal q f v = g v) ↔
    ∃ d e : ℂ, ∀ x ∈ C, dual q g x =
      d * phase q (-(x*h)) + e * phase q (-(x*k)) := by
  constructor
  · rintro ⟨f,hf,he⟩
    refine ⟨g h - signal q f h, g k - signal q f k, fun x hx => ?_⟩
    have H := inverse_left q f x
    rw [fill_unique hk he, dual_fill, hf x hx, mul_zero] at H
    apply sub_eq_zero.mp
    calc
      _ = dual q g x - (g h - signal q f h) * phase q (-(x*h))
          - (g k - signal q f k) * phase q (-(x*k)) := by ring
      _ = _ := H
  · rintro ⟨d,e,hd⟩
    refine ⟨invert q (fill g h k d e), fun x hx => ?_, fun v vh vk => ?_⟩
    · rw [invert, dual_fill, hd x hx]
      ring
    · rw [reconstruct]
      exact fill_off d e vh vk

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
