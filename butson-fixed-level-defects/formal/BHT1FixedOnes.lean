module

public import BHT1LiteralGroup
public import BHC5BalanceTensor
import BHC5Rectangle
import BHC5WordFixed

public section

/- Apply the closed fixed-vector test at exactly one tensor slot. The
   singleton word equivalence removes even the harmless Fin 1 wrapper. -/
namespace Butson.TensorScale.Literal

open Butson.SheetMeasure
open Moments (fixed tensor mem_fixed letters_iff)
open Physical (Balanced)

/-- Identify a single site with the word of length one containing it. -/
private def solo (J : Type) : J ≃ (Fin 1 → J) where
  toFun j _ := j
  invFun w := w 0
  left_inv _ := rfl
  right_inv w := by
    funext t
    exact congrArg w (Subsingleton.elim 0 t)

private theorem one_test {J : Type} [Fintype J] [DecidableEq J] (M : Matrix J J ℂ) :
    (tensor 1 M).mulVec (fun _ => (1 : ℂ)) = (fun _ => 1) ↔
      M.mulVec (fun _ => (1 : ℂ)) = (fun _ => 1) := by
  have row (i : J) :
      (tensor 1 M).mulVec (fun _ => (1 : ℂ)) (solo J i) =
        M.mulVec (fun _ => (1 : ℂ)) i := by
    let f : (Fin 1 → J) → ℂ := fun j => tensor 1 M (solo J i) j * 1
    change (∑ j, f j) = ∑ j, M i j * 1
    rw [← (solo J).sum_comp f]
    apply Finset.sum_congr rfl
    intro j _
    change (∏ _t : Fin 1, M i j) * 1 = M i j * 1
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_one]
  constructor
  · intro h
    funext i
    exact (row i).symm.trans (congrFun h (solo J i))
  · intro h
    funext w
    obtain ⟨i,rfl⟩ := (solo J).surjective w
    exact (row i).trans (congrFun h i)

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  {q : ℕ} [NeZero q] {ξ : ℂ} (H : Matrix I I ℂ)
  (hz : IsPrimitiveRoot ξ q) (ht : ∀ i j, H i j ^ q = 1) (h : Balanced H)

theorem fixed_ones (g : joint H hz ht h) :
    (action H hz ht h g).mulVec (fun _ => (1 : ℂ)) = (fun _ => 1) := by
  let v : (Fin 1 → I × I) → ℂ := fun _ => 1
  have test := letters_iff (forget I) (forget_continuous I)
    (Set.range (letter H hz ht h)) 1 v
  have keep : v ∈ fixed ((tensor 1).comp (action H hz ht h)) := by
    refine test.mpr ?_
    rintro _ ⟨u,rfl⟩
    apply (one_test (rectangle (Cyclo.twist H u))).mpr
    have hu := all_balanced hz ht h u
    exact rectangle_fixes_rows (A := Cyclo.twist H u) hu.flat hu.rows (fun _ => 1)
  exact (one_test (action H hz ht h g)).mp ((mem_fixed _ _).mp keep g)

theorem fixed_vector : ∃ v : I × I → ℂ,
    v ≠ 0 ∧ ∀ g, (action H hz ht h g).mulVec v = v := by
  refine ⟨fun _ => 1,?_,fixed_ones H hz ht h⟩
  intro eq
  let i := Classical.choice (inferInstance : Nonempty I)
  exact (one_ne_zero : (1 : ℂ) ≠ 0) (congrFun eq (i,i))

end Butson.TensorScale.Literal
