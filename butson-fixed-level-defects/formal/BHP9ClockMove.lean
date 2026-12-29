module

public import BHP9ClockFrame
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

public section

/- The same letter acts on all sites. Clock modes are columns of E;
   their eigenvalues multiply, not their eigenspace dimensions. -/
noncomputable section
namespace BHP9.Clock.ProductFrame
open Butson.SheetMeasure.Moments (tensor)

variable {I C J : Type} [Fintype I] [DecidableEq I]
  [Fintype C] [DecidableEq C] [Fintype J] [DecidableEq J] {r : ℕ}

/-- Product of the one-site eigenphases along a frequency word. -/
@[expose] def phase (d : C → ℂ) (z : Fin r → C) : ℂ := ∏ i, d (z i)

private theorem diagonal (D E : Matrix C C ℂ) (d : C → ℂ)
    (hd : ∀ c z, (D * E) c z = E c z * d z) (x z : Fin r → C) :
    (tensor r D * tensor r E) x z = tensor r E x z * phase d z := by
  rw [← map_mul (tensor r)]
  change (∏ i, (D * E) (x i) (z i)) = (∏ i, E (x i) (z i)) * ∏ i, d (z i)
  simp only [hd, Finset.prod_mul_distrib]

private theorem times (e : J ≃ I × C) (A : Matrix J J ℂ)
    (B : Matrix I I ℂ) (D : Matrix C C ℂ)
    (h : ∀ x y, A x y = B (e x).1 (e y).1 * D (e x).2 (e y).2)
    (x : Fin r → J) (y : Fin r → I) (c : Fin r → C) :
    tensor r A x (pack e r (y,c)) =
      tensor r B (seedPart e x) y * tensor r D (clockPart e x) c := by
  change (∏ i, A (x i) (e.symm (y i,c i))) =
    (∏ i, B (e (x i)).1 (y i)) * ∏ i, D (e (x i)).2 (c i)
  simp only [h, Equiv.apply_symm_apply, Finset.prod_mul_distrib]

theorem move (e : J ≃ I × C) (A : Matrix J J ℂ)
    (B : Matrix I I ℂ) (D E : Matrix C C ℂ) (d : C → ℂ)
    (h : ∀ x y, A x y = B (e x).1 (e y).1 * D (e x).2 (e y).2)
    (hd : ∀ c z, (D * E) c z = E c z * d z) (v : Columns I C r) :
    (tensor r A).mulVec (up e E r v) =
      up e E r (fun z => phase d z • (tensor r B).mulVec (v z)) := by
  funext x
  let f (w : Fin r → J) := tensor r A x w * up e E r v w
  let a := seedPart e x
  let b := clockPart e x
  change (∑ w, f w) = ∑ z, tensor r E b z *
    (phase d z * ∑ y, tensor r B a y * v z y)
  rw [← Equiv.sum_comp (pack e r) f, Fintype.sum_prod_type]
  calc
    _ = ∑ y, tensor r B a y *
        ((tensor r D).mulVec ((tensor r E).mulVec (fun z => v z y))) b := by
      refine Finset.sum_congr rfl ?_
      intro y _
      change (∑ c, f (pack e r (y,c))) = tensor r B a y *
        ∑ c, tensor r D b c * (tensor r E).mulVec (fun z => v z y) c
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro c _
      unfold f up
      rw [times e A B D h, seed_pack, clock_pack, mul_assoc]
    _ = ∑ y, ∑ z, tensor r E b z * (phase d z * (tensor r B a y * v z y)) := by
      refine Finset.sum_congr rfl ?_
      intro y _
      rw [Matrix.mulVec_mulVec]
      change tensor r B a y * (∑ z, (tensor r D * tensor r E) b z * v z y) = _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro z _
      rw [diagonal D E d hd]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]

end BHP9.Clock.ProductFrame
end
