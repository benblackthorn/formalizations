module

public import ConductorDescent.Interval.Small.Eight.Probe

/-!
# Reading one order-two character on the quotient of order four
-/

public section

namespace ConductorDescent.Interval.Small.EightSites

open Finset
open scoped Classical

universe u v

variable {G : Type u} [Group G] [Fintype G] {Q : Type v} [CommGroup Q] [Fintype Q]
variable {k : ℕ} {A B : G → ℂ} {ξ : ℂ}
open Boundary SmallNorm
open NineSites (probeWeight)
variable {z : ℂ} {w : Fin 3 → ZMod 3}

/-- The order-two character on the first bit, with values taken modulo three. -/
@[expose]
def sign (u : Bool × Bool) : ZMod 3 := if u.1 then -1 else 1

/-- Sum the test on all ordered letter ratios with the product of their two signs. -/
@[expose]
noncomputable def test (v : Fin 8 → Bool × Bool) (L : Fin 8 → ℂ)
    (f : ℂ → ZMod 3) : ZMod 3 :=
  ∑ i, ∑ j, sign (v i) * sign (v j) * f (L i / L j)

namespace Chart

variable (C : Chart G Q) (s : Fin 8 ≃ G)

/-- Sign of the lag under the quotient character that sends b to −1. -/
noncomputable def weight (t : G) : ZMod 3 :=
  if C.π t = C.T.b ∨ C.π t = C.T.a * C.T.b then -1 else 1

omit [Fintype Q] in
theorem multiply (i j : Fin 8) :
    sign (C.tag s i) * sign (C.tag s j) = C.weight ((s i)⁻¹ * s j) := by
  have h := C.between s (by decide : 0 < 718) i j
  rw [across,C.x,C.x] at h
  simp only [weight,← h,sign]
  cases (C.tag s i).1 <;> cases (C.tag s j).1 <;> decide

omit [Fintype Q] in
theorem by_lags (A : G → ℂ) (f : ℂ → ZMod 3) :
    test (C.tag s) (A ∘ s) f = ∑ t, C.weight t * ∑ x, f (A x / A (x*t)) := by
  let F (x y : G) := C.weight (x⁻¹ * y) * f (A x / A y)
  have eq : test (C.tag s) (A ∘ s) f = ∑ i, ∑ j, F (s i) (s j) := by
    simp only [test,C.multiply,Function.comp_apply,F]
  rw [eq,sum_lags]
  simp only [F,inv_mul_cancel_left,mul_sum]

omit [Fintype Q] in
theorem combine (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 8)
    (pair : (A,B) ∈ normalizedPairs k G) (u : Fin 8 ≃ G)
    (ne : z ^ 3 ≠ 1) (zero : ∑ i, w i = 0) :
    test (C.tag s) (A ∘ s) (probe z w) + test (C.tag u) (B ∘ u) (probe z w) = 0 := by
  have base : probe z w 1 = 0 := off_phase (by rw [one_pow]; exact ne.symm) w
  have ha : IsRow k A := pair.1.1
  have hb : IsRow k B := pair.1.2.1
  rw [C.by_lags,C.by_lags,← sum_add_distrib]
  apply sum_eq_zero
  intro t _
  rw [← mul_add]
  suffices (∑ x, probe z w (A x / A (x*t))) + (∑ x, probe z w (B x / B (x*t))) = 0 by
    rw [this,mul_zero]
  by_cases eq : t = 1
  · simp [eq,div_self (letter_ne_zero ho.pos.ne' (ha _)),
      div_self (letter_ne_zero ho.pos.ne' (hb _)),base]
  have bal := Triangles.balanced_eight ho (least.symm ▸ Nat.minFac_dvd k) size pair t eq
  have h := cancels bal z zero
  rw [Fintype.sum_sum_type,Fintype.sum_option,Fintype.sum_option] at h
  simp only [correctedList,completedRow,Sum.elim_inl,Sum.elim_inr,Option.elim_none,
    Option.elim_some,base,zero_add,star_eq_inv ho.pos.ne' (ha _),
    star_eq_inv ho.pos.ne' (hb _),← div_eq_mul_inv] at h
  exact h

end Chart

end ConductorDescent.Interval.Small.EightSites
