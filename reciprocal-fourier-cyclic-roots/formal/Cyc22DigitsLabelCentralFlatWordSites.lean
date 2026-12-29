module

public import Cyc22DigitsLabelCentralFlatEleventh
import Mathlib.Data.Finset.BooleanAlgebra

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open C22Digits.Center (entry)
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- The fibre includes the two omitted labels themselves. -/
@[expose] def fibre (y z s : F) : Keys := by
  classical
  exact Finset.univ.filter fun x => same y z x s

theorem fibre_mem {x y z s : F} : x ∈ fibre y z s ↔ same y z x s := by
  classical
  simp only [fibre,Finset.mem_filter,Finset.mem_univ,true_and]

variable (q : C22ProjectiveRoot) (h : F) (d : Bool) {s y z : F}

theorem major_zero (x : F) :
    majorWave q h d y z s x = 0 ↔ same y z x s := by
  have he := target_signal q h x y z (entry q (tone d) s z) (-entry q (tone d) s y) (tone d)
  change majorWave q h d y z s x * capWave q (h*x) = _ at he
  rw [← entry_test q (tone_ne d),← he,mul_eq_zero]
  exact ⟨Or.inl,fun e => e.resolve_right (capWave_ne _ _)⟩

theorem major_live (s y z : F) : live (majorWave q h d y z s) = (fibre y z s)ᶜ := by
  ext x
  rw [live_mem,Finset.mem_compl,fibre_mem]
  exact not_congr (major_zero q h d x)

theorem minor_live (s : F) (hyz : y ≠ z) :
    live (minorWave q h d y z s) = {y,z} := by
  refine Finset.Subset.antisymm ?_ ?_
  · intro x hx
    exact twin_support q h y z (entry q (tone d) s z) (-entry q (tone d) s y) x (live_mem.mp hx)
  intro x hx
  rw [live_mem]
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with heq|heq
  · subst x
    exact twin_first (v := -entry q (tone d) s y) hyz (entry_ne q (tone_ne d) s z)
  · subst x
    intro e
    have he := twin_signal q h z y z (entry q (tone d) s z) (-entry q (tone d) s y)
    change minorWave q h d y z s z * capWave q (h*z) = _ at he
    rw [e,zero_mul,ite_eq_right hyz,ite_eq_left rfl,zero_mul,zero_add] at he
    exact mul_ne_zero (by norm_num : (11 : ℂ) ≠ 0)
      (neg_ne_zero.mpr (entry_ne q (tone_ne d) _ _)) he.symm

open Classical in
theorem response_live (s : F) (hyz : y ≠ z) :
    live (response q h (tone d) y z s) =
      if diagonal y z s then Finset.univ.erase h else Finset.univ := by
  classical
  ext r
  rw [live_mem]
  have he := response_zero (q := q) (h := h) (r := r) (s := s) (tone_ne d) hyz
  by_cases hd : diagonal y z s
  · rw [ite_eq_left hd,Finset.mem_erase]
    constructor
    · intro hzero
      exact ⟨fun e => hzero (he.mpr ⟨hd,e⟩),Finset.mem_univ _⟩
    · intro hr hzero
      exact hr.1 (he.mp hzero).2
  · rw [ite_eq_right hd]
    simp only [Ne,he,hd,false_and,not_false_eq_true,Finset.mem_univ]

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
