/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Covering from a periodization equal to one

Let `f ≥ 0` have periodization one over the lattice of the points `L z`, and let
`f(y) ≤ c f(y/2)` outside the ball of radius `R`, with `c 2^n < 1`. Then every translate
`x + L` meets that ball. The periodization of `f(·/2)` is `2^n`, since the lattice splits
into `2^n` classes modulo twice the lattice.
-/

public section

noncomputable section
open Set
open scoped ENNReal BigOperators
namespace HadamardCount.LatticePoints

private def dyadicTranslate {n : ℕ} (r : Fin n → Fin 2) : Fin n → ℤ := fun i => (r i).val

private def dyadicIndex (n : ℕ) : ((Fin n → Fin 2) × (Fin n → ℤ)) ≃ (Fin n → ℤ) where
  toFun p := dyadicTranslate p.1 + (2:ℕ) • p.2
  invFun z := (fun i => ⟨(z i % 2).toNat,by omega⟩,fun i => z i/2)
  left_inv p := by
    apply Prod.ext
    · funext i
      apply Fin.ext
      change (((p.1 i).val + 2*p.2 i : ℤ)%2).toNat = (p.1 i).val
      have h := (p.1 i).isLt
      omega
    · funext i
      change ((p.1 i).val+2*p.2 i : ℤ)/2 = p.2 i
      have h := (p.1 i).isLt
      omega
  right_inv z := by
    funext i
    change ((z i%2).toNat:ℤ)+2*(z i/2) = z i
    omega

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- If `f` has periodization one over `L`, then `∑_z f((L z + x)/2) = 2^n`. -/
theorem dyadic_sum_of_normalized_period (L : (Fin n → ℤ) →+ E) (f : E → ℝ≥0∞)
    (hperiod : ∀ x:E, (∑' z, f (L z+x))=1) (x:E) :
    (∑' z, f ((1/2:ℝ) • (L z+x))) = (2:ℝ≥0∞)^n := by
  let F := fun p : (Fin n → Fin 2) × (Fin n → ℤ) =>
    f (L p.2+(1/2:ℝ) • (L (dyadicTranslate p.1)+x))
  have h (p) : f ((1/2:ℝ) • (L (dyadicIndex n p)+x))=F p := by
    change f ((1/2:ℝ) • (L (dyadicTranslate p.1+(2:ℕ) • p.2)+x))=_
    rw [map_add,map_nsmul,two_nsmul,smul_add,smul_add,smul_add]
    unfold F
    rw [smul_add]
    congr 1
    have he (v:E) : (1/2:ℝ) • v+(1/2:ℝ) • v=v := by rw [←add_smul]; norm_num
    rw [he]
    abel
  calc
    _ = ∑' p, F p := ((dyadicIndex n).tsum_eq _).symm.trans (tsum_congr h)
    _ = ∑' r:Fin n → Fin 2, ∑' z:Fin n→ℤ, f (L z+(1/2:ℝ) • (L (dyadicTranslate r)+x)) :=
      tsum_prod'
    _ = _ := by simp only [hperiod]; rw [tsum_fintype]; simp

/-- Every translate `x + L` meets the closed ball of radius `R` about the origin when `f`
has periodization one, `f(y) ≤ c f(y/2)` for `‖y‖ > R`, and `c 2^n < 1`. -/
theorem cover_of_dyadic_period (L : (Fin n → ℤ) →+ E) (f : E → ℝ≥0∞)
    (hperiod : ∀ x:E, (∑' z, f (L z+x))=1) (R : ℝ) (c : ℝ≥0∞)
    (hrad : ∀ y:E, R<‖y‖ → f y ≤ c*f ((1/2:ℝ) • y)) (hc : c*2^n<1) (x:E) :
    ∃ z, ‖L z+x‖ ≤ R := by
  by_contra! hn
  have hle : (1:ℝ≥0∞) ≤ c*2^n := by
    calc
      _ = ∑' z, f (L z+x) := (hperiod x).symm
      _ ≤ ∑' z, c*f ((1/2:ℝ) • (L z+x)) := tsum_le_tsum (fun z => hrad _ (hn z))
      _ = _ := by rw [ENNReal.tsum_mul_left,dyadic_sum_of_normalized_period L f hperiod]
  exact (not_le_of_gt hc) hle

end HadamardCount.LatticePoints
