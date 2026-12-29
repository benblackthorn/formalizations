module

public import BHT1StrictPeak
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Algebra.Monoid

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.GroupWithZero

public section

/- A finite feature map for every paired power. The order of the
   arguments below produces y⁻¹x; no independent second Haar element. -/
namespace Butson.TensorScale.Index

open scoped ComplexConjugate

variable {J : Type*} [Fintype J]

/-- Products of one coordinate with a conjugate coordinate, divided by `D`. -/
noncomputable def double (D : ℕ) (v : J → ℂ) (p : J × J) :=
  v p.1 * conj (v p.2) / (D : ℂ)

theorem gram_double (D : ℕ) (v w : J → ℂ) :
    gram (double D v) (double D w) = (mass (gram v w / (D : ℂ)) : ℂ) := by
  have sq (z : ℂ) : (mass z : ℂ) = z * conj z := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]; rfl
  rw [sq]
  unfold gram
  rw [Fintype.sum_prod_type,div_eq_mul_inv,Finset.sum_mul,map_sum,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [double,div_eq_mul_inv,map_mul,map_inv₀,Complex.conj_natCast,
    starRingEnd_self_apply]
  ring

/-- Tensor coordinates of a vector with the factors indexed by word positions. -/
noncomputable def word (r : ℕ) (v : J → ℂ) (p : Fin r → J) := ∏ i, v (p i)

theorem gram_word (r : ℕ) (v w : J → ℂ) :
    gram (word r v) (word r w) = gram v w ^ r := by
  calc
    _ = ∑ p : Fin r → J, ∏ i, (v (p i) * conj (w (p i))) := by
      simp only [gram,word,map_prod,Finset.prod_mul_distrib]
    _ = ∏ _i : Fin r, ∑ j, v j * conj (w j) :=
      (Fintype.prod_sum (κ := fun _ : Fin r => J)
        (fun _ j => v j * conj (w j))).symm
    _ = _ := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,gram]

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
  (A : G →* Matrix ι ι ℂ)

/-- Tensor vector whose inner products encode powers of the normalized squared trace. -/
noncomputable def feature (r : ℕ) (x : G) :=
  word r (double (Fintype.card ι) (cells (A x)))

theorem gram_feature (unit : ∀ x, A x ∈ unitary (Matrix ι ι ℂ)) (r : ℕ) (x y : G) :
    gram (feature A r x) (feature A r y) = ((mass (traceValue A (y⁻¹*x))^r : ℝ) : ℂ) := by
  have adj : star (A y) = A y⁻¹ := by
    calc
      _ = star (A y) * (A y * A y⁻¹) := by rw [← map_mul,mul_inv_cancel,map_one,mul_one]
      _ = _ := by rw [← mul_assoc,(Unitary.mem_iff.mp (unit y)).1,one_mul]
  unfold feature
  rw [gram_word,gram_double,gram_cells,adj,← map_mul,Complex.ofReal_pow,traceValue]

theorem feature_continuous [TopologicalSpace G] (ca : ∀ i j, Continuous fun x => A x i j)
    (r : ℕ) (p : Fin r → ((ι × ι) × (ι × ι))) :
    Continuous fun x => feature A r x p := by
  unfold feature word
  apply continuous_finsetProd (f := fun i x => double (Fintype.card ι) (cells (A x)) (p i))
  intro i _
  exact ((ca (p i).1.2 (p i).1.1).mul
    (Complex.continuous_conj.comp (ca (p i).2.2 (p i).2.1))).div_const _

theorem cyclic (x y : G) : traceValue A (x*y) = traceValue A (y*x) := by
  unfold traceValue
  rw [map_mul,map_mul,Matrix.trace_mul_comm]

end Butson.TensorScale.Index
