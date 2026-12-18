module

public import ConductorDescent.Interval.NineConstant
public import ConductorDescent.Interval.PrismMarks
import ConductorDescent.Interval.ThirdBinary

/-!
# Paired overlaps for the equal binary shape

The complement of grade zero is precisely grade one.
Reversing the convention of the second row reverses
its overlap lag, which does not change the value.
-/

public section

namespace ConductorDescent.Interval.Nine

universe u v

open Boundary Finset Digits
open scoped Classical

variable {G : Type u} [Group G] [Fintype G] {H : Type v} [CommGroup H] [Fintype H]
  {a b : G → Fin 49} {ε : Bool} {π : G →* H}

omit [Group G] in
private theorem complement (h : Uniform (adjoin a) (counts (0,1,1) 1)) :
    (sites (grade ∘ a) 0)ᶜ = sites (grade ∘ a) 1 := by
  ext x
  simp only [sites,mem_compl,mem_filter,mem_univ,true_and,Function.comp_apply]
  exact (by decide : ∀ i, 0 < counts (0,1,1) 1 i → (i ≠ 0 ↔ i = 1)) _ (h.used x)

omit [Fintype G] in
private theorem viewed (π : G →* H) (S : Finset G) (ε : Bool) (t : H) :
    dot (population (view π ε) S) t = dot (population π S) t := by
  cases ε
  · rfl
  have eq (x : H) : population (view π true) S x = population π S x⁻¹ := by
    unfold population
    congr 1
    ext y
    simp [view,inv_eq_iff_eq_inv]
  rw [← dot_inv (population π S),dot,dot]
  conv_lhs => rw [← Equiv.sum_comp (Equiv.inv H)]
  simp only [eq,Equiv.inv_apply,inv_inv,mul_inv]

theorem overlap (h : Oriented a b Prism.equal ε) (n : Fintype.card G = 27)
    (nine : Fintype.card H = 9) (onto : Function.Surjective π) {t : H} (ne : t ≠ 1) :
    dot (fun x => Digits.table π (grade ∘ a) x 1) t +
    dot (fun x => Digits.table (view π ε) (grade ∘ b) x 1) t = 42 := by
  have shape : Third.Binary Prism.equal := by unfold Third.Binary Only; decide
  have cuts := shape.cuts h
  rw [complement h.left,complement h.right] at cuts
  unfold Digits.table
  rw [viewed]
  exact (totals n nine onto (h.left.grades 1) (h.right.grades 1) cuts).off nine ne

end ConductorDescent.Interval.Nine
