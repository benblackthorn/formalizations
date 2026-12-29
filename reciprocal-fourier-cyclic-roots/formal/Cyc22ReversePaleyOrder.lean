module

import Cyc22ReverseMirrorHoles
public import Cyc22ReversePaleyBranch

/-! The same two actual row holes determine the oriented slope, not just its square. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Mirror

attribute [local instance] primeFact

theorem actual_holes {U : Shore} {s t : Fin 2} {a b : F} (hb : b ≠ 0)
    (z : Layout (pulled a b (keys U s)) (pulled a b (keys U t))) :
    (keys U s ∪ keys U t)ᶜ = ({a+b,a-b} : Keys) := by
  apply pull_injective a hb
  rw [holes z,← ends,pull_copy_id a hb]

theorem ordered_pair {a b c d : F} (hb : b ≠ 0)
    (h : ({a+b,a-b} : Keys) = {c+d,c-d}) : a = c ∧ (b = d ∨ b = -d) := by
  have he : a+b ≠ a-b := by
    intro j
    apply twice_live hb
    linear_combination j
  have hp : a+b ∈ ({c+d,c-d} : Keys) := by rw [← h]; simp
  have hm : a-b ∈ ({c+d,c-d} : Keys) := by rw [← h]; simp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp hm
  have h2 : (2:F) ≠ 0 := by decide
  rcases hp with hp | hp <;> rcases hm with hm | hm
  · exact False.elim (he (hp.trans hm.symm))
  · refine ⟨?_,Or.inl ?_⟩
    · apply mul_left_cancel₀ h2
      linear_combination hp + hm
    apply mul_left_cancel₀ h2
    linear_combination hp - hm
  · refine ⟨?_,Or.inr ?_⟩
    · apply mul_left_cancel₀ h2
      linear_combination hp + hm
    apply mul_left_cancel₀ h2
    linear_combination hp - hm
  exact False.elim (he (hp.trans hm.symm))

theorem unique_row {U : Shore} {s t i j : Fin 2} {a b c d : F}
    (hr : s ≠ t) (hi : i ≠ j) (hb : b ≠ 0) (hd : d ≠ 0)
    (z : Layout (pulled a b (keys U s)) (pulled a b (keys U t)))
    (g : Layout (pulled c d (keys U i)) (pulled c d (keys U j)))
    (hy : pulled a b (keys U t) = short) (hw : pulled c d (keys U j) = short) :
    s = i ∧ a = c ∧ b = d := by
  obtain ⟨h1,h2⟩ := same_slots hr hi hb hd z g
  subst i j
  obtain ⟨h3,h4⟩ := ordered_pair hb ((actual_holes hb z).symm.trans (actual_holes hd g))
  subst c
  refine ⟨rfl,rfl,h4.resolve_right ?_⟩
  intro h5
  rw [h5,refl_pull,hw] at hy
  exact no_reflection hy

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Paley
