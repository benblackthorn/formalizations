module

public import BHP3PivotPin

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/- The same erased chart over every extension field. A remaining
free row i has E(i,p)=0, so its recovery equation stays literal. -/
namespace BHP3Rect.Pivot

variable {I K L : Type} [DecidableEq I] [Field K] [Field L]

/-- Subtract the pivot column times the normalized constraint from the expansion matrix. -/
noncomputable def trim (E : I → I → K) (a : I → K) (p i j : I) : K :=
  E i j - E i p * (a p)⁻¹ * a j

variable {s : Finset I} {p : I} {a : I → K} {E : I → I → K}

theorem trim_free (h : Free s E) (hp : p ∈ s) (a : I → K) :
    Free (s.erase p) (trim E a p) := by
  intro i hi j hj
  obtain ⟨ine,his⟩ := Finset.mem_erase.mp hi
  have hjs := (Finset.mem_erase.mp hj).2
  rw [trim,h i his j hjs,h i his p hp,ite_eq_right ine,zero_mul,zero_mul,sub_zero]

theorem trim_eval (σ : K →+* L) (hp : p ∈ s)
    (a : I → K) (E : I → I → K) (x : I → L) :
    expand σ (s.erase p) (trim E a p) x = expand σ s E (pin σ s p a x) := by
  funext i
  have he : (∑ j ∈ s.erase p, σ (E i j) * pin σ s p a x j) =
      ∑ j ∈ s.erase p, σ (E i j) * x j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [unaffected σ a x j hj]
  have hm : (∑ j ∈ s.erase p, σ (E i p) * σ ((a p)⁻¹) * σ (a j) * x j) =
      σ (E i p) * σ ((a p)⁻¹) * (∑ j ∈ s.erase p, σ (a j) * x j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)
  rw [expand,expand,← Finset.add_sum_erase s _ hp,he,pin,ite_eq_left rfl]
  simp only [trim,map_sub,map_mul,sub_mul,Finset.sum_sub_distrib,hm]
  ring1

theorem trim_old (σ : K →+* L) (h : Free s E) (hp : p ∈ s)
    (ha : a p ≠ 0) (x : I → L) :
    expand σ (s.erase p) (trim E a p) x = x ↔
      (∑ j ∈ s, σ (a j) * x j) = 0 ∧ expand σ s E x = x := by
  rw [trim_eval σ hp]
  constructor
  · intro e
    have hz := pin_zero σ hp ha x
    have hx : ∀ i ∈ s, x i = pin σ s p a x i := by
      intro i hi
      exact (congrFun e i).symm.trans (free_read h σ _ hi)
    refine ⟨?_,?_⟩
    · refine Eq.trans ?_ hz
      apply Finset.sum_congr rfl
      intro j hj
      rw [hx j hj]
    · exact (same_free σ hx).trans e
  · rintro ⟨hz,he⟩
    rw [pin_fixed σ hp ha hz,he]

end BHP3Rect.Pivot
