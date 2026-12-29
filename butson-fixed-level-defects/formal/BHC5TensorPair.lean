module

public import BHC5OrdinaryTrace
public import Mathlib.Data.Fintype.Prod

import Mathlib.Data.Fintype.BigOperators

public section

/-! Product action on regrouped PHASE cells. It is restricted to one
given paired subgroup; no independence of the seed and clock images. -/

noncomputable section
namespace Butson.SheetMeasure.Moments

variable {D P ι κ : Type*} [Group D] [Group P]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Product representation acting separately in the seed and Fourier coordinates. -/
@[expose] def productAction (A : D →* Matrix ι ι ℂ) (W : P →* Matrix κ κ ℂ) :
    (D × P) →* Matrix (ι × κ) (ι × κ) ℂ where
  toFun x := Matrix.of fun i j => A x.1 i.1 j.1 * W x.2 i.2 j.2
  map_one' := by
    apply Matrix.ext
    rintro ⟨i,a⟩ ⟨j,b⟩
    change A 1 i j * W 1 a b = (1 : Matrix (ι × κ) (ι × κ) ℂ) (i,a) (j,b)
    by_cases h : i = j <;> by_cases k : a = b <;> simp [map_one, Matrix.one_apply, h, k]
  map_mul' := by
    intro x y
    apply Matrix.ext
    rintro ⟨i,a⟩ ⟨j,b⟩
    change A (x.1 * y.1) i j * W (x.2 * y.2) a b =
      ∑ p : ι × κ, (A x.1 i p.1 * W x.2 a p.2) * (A y.1 p.1 j * W y.2 p.2 b)
    rw [map_mul, map_mul, Matrix.mul_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun c _ => by ring)

theorem product_trace (A : D →* Matrix ι ι ℂ) (W : P →* Matrix κ κ ℂ) (x : D × P) :
    (productAction A W x).trace = (A x.1).trace * (W x.2).trace := by
  change (∑ i : ι × κ, A x.1 i.1 i.1 * W x.2 i.2 i.2) =
    (∑ i, A x.1 i i) * ∑ j, W x.2 j j
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])

/-- Restrict the product representation to the subgroup of compatible twists. -/
@[expose] def onLift (L : Subgroup (D × P)) (A : D →* Matrix ι ι ℂ) (W : P →* Matrix κ κ ℂ) :
    L →* Matrix (ι × κ) (ι × κ) ℂ := (productAction A W).comp L.subtype

variable [TopologicalSpace D] [TopologicalSpace P]

theorem lift_continuous (L : Subgroup (D × P)) (A : D →* Matrix ι ι ℂ)
    (W : P →* Matrix κ κ ℂ) (ca : ∀ i j, Continuous fun g => A g i j)
    (cw : ∀ i j, Continuous fun t => W t i j) :
    ∀ i j, Continuous fun x : L => onLift L A W x i j :=
  fun i j => ((ca i.1 j.1).comp continuous_subtypeVal.fst).mul
    ((cw i.2 j.2).comp continuous_subtypeVal.snd)

end Butson.SheetMeasure.Moments
end
