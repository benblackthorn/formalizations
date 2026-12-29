module

public import Cyc22ReversePaleyWitness

/-! The literal four-point equality stencil, including the zero entry. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
  (tone_zero)

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
  renaming tone_plus → tone_pos

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
  renaming tone_minus → tone_neg

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror

attribute [local instance] primeFact

theorem tone_eq_zero {x : F} : tone x = 0 ↔ x = 0 := by
  by_cases h : x = 0
  · simp [h,tone_zero]
  rcases (classes x).resolve_left h with j | j
  · simp [tone_pos j,h]
  simp [tone_neg j,h]

theorem word_zero {x a : F} : word x a = 0 ↔ x = a := by
  rw [word,tone_eq_zero,sub_eq_zero]

theorem word_unit {x a : F} (hx : x ≠ a) : word x a = 1 ∨ word x a = -1 := by
  rcases (classes (x-a)).resolve_left (sub_ne_zero.mpr hx) with h | h
  · exact Or.inl (tone_pos h)
  exact Or.inr (tone_neg h)

theorem flip (x a : F) : word a x = -word x a := word_dir x a

theorem tone_cast (x : F) : (tone x : F) = x^5 := by
  rcases classes x with rfl | h | h
  · simp [tone_zero]
  · rw [tone_pos h,h,Int.cast_one]
  rw [tone_neg h,h,Int.cast_neg,Int.cast_one]

theorem word_eq (x a b : F) : word x a = word x b ↔ (x-a)^5 = (x-b)^5 := by
  constructor
  · intro h
    rw [← tone_cast,← tone_cast]
    exact congrArg (fun n : ℤ => (n : F)) h
  intro h
  have hh : x-a = 0 ↔ x-b = 0 := by
    constructor
    · intro j
      by_contra hn
      exact pow_ne_zero 5 hn (by rw [← h,j]; simp)
    intro j
    by_contra hn
    exact pow_ne_zero 5 hn (by rw [h,j]; simp)
  simp only [word,tone,hh,h]

/-- Four positions symmetric about the centre at two and four steps. -/
abbrev stencil (m h : F) : Keys := {m+2*h,m-2*h,m+4*h,m-4*h}

theorem stencil_eq {m h : F} (hh : h ≠ 0) (e : F) :
    word e (m+h) = word e (m-h) ↔ e ∈ stencil m h := by
  have he : (e-(m-h))^5 - (e-(m+h))^5 =
      -h * (e-(m+2*h)) * (e-(m-2*h)) * (e-(m+4*h)) * (e-(m-4*h)) := by
    have hc : (11 : F) = 0 := by decide
    linear_combination (h*(e-m)^4 + 6*h^5) * hc
  rw [word_eq,eq_comm,← sub_eq_zero,he]
  simp only [mul_eq_zero,neg_eq_zero,hh,false_or,sub_eq_zero,stencil,Finset.mem_insert,
    Finset.mem_singleton,or_assoc]

theorem twin_stencil {m h : F} (hh : h ≠ 0) (D : Keys) :
    Twins D (m+h) (m-h) ↔ D ⊆ stencil m h := by
  have he (e : F) : word (m+h) e = word (m-h) e ↔ e ∈ stencil m h := by
    rw [flip e (m+h),flip e (m-h),neg_inj,stencil_eq hh]
  exact ⟨fun hi e hj => (he e).mp (hi e hj),fun hi e hj => (he e).mpr (hi hj)⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
