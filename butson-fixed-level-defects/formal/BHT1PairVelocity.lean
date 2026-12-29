module

public import BHT1DiagonalRanks
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.Deriv.Basic

import BHT1PairedRead
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

public section

/- The two real-linear legs multiply to the actual paired representation.
   The second leg is conjugate, with no transpose or independent group element. -/
namespace Butson.TensorScale.Micro

open scoped ComplexConjugate Matrix.Norms.Operator

variable {G : Type*} [Group G] {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
local notation "MX" => Matrix J J ℂ
local notation "PM" => Matrix (J × J) (J × J) ℂ

/-- Act on the first tensor coordinate while fixing the second. -/
noncomputable def firstLeg : MX →ₗ[ℝ] PM where
  toFun X := Matrix.of fun p q => if p.2 = q.2 then X p.1 q.1 else 0
  map_add' X Y := by
    apply Matrix.ext
    intro p q
    by_cases h : p.2 = q.2 <;> simp [h]
  map_smul' c X := by
    apply Matrix.ext
    intro p q
    by_cases h : p.2 = q.2 <;> simp [h]

/-- Act by the complex conjugate on the second tensor coordinate. -/
noncomputable def secondLeg : MX →ₗ[ℝ] PM where
  toFun X := Matrix.of fun p q => if p.1 = q.1 then Complex.conjCLE (X p.2 q.2) else 0
  map_add' X Y := by
    apply Matrix.ext
    intro p q
    by_cases h : p.1 = q.1 <;> simp [h, map_add]
  map_smul' c X := by
    apply Matrix.ext
    intro p q
    by_cases h : p.1 = q.1
    · change (if p.1 = q.1 then Complex.conjCLE (c • X p.2 q.2) else 0) =
        c • (if p.1 = q.1 then Complex.conjCLE (X p.2 q.2) else 0)
      rw [ite_eq_left h, ite_eq_left h, map_smul]
    · simp [h]

/-- Kronecker product of a matrix with its entrywise conjugate. -/
noncomputable def couple (X : MX) : PM := firstLeg X * secondLeg X

/-- Derivative at the identity of pairing a matrix with its conjugate. -/
noncomputable def pushPair : MX →ₗ[ℝ] PM := firstLeg + secondLeg

/-- Read diagonal output rows and sum over the second input coordinate. -/
noncomputable def readPair : PM →ₗ[ℝ] MX where
  toFun Y := Matrix.of fun i j => ∑ l : J, Y (i,i) (j,l)
  map_add' X Y := by
    apply Matrix.ext
    intro i j
    simp [Finset.sum_add_distrib]
  map_smul' c X := by
    apply Matrix.ext
    intro i j
    simp [Finset.smul_sum]

omit [Fintype J] [Nonempty J] in
theorem firstLeg_one : firstLeg (1 : MX) = 1 := by
  apply Matrix.ext
  rintro ⟨i,k⟩ ⟨j,l⟩
  by_cases a : i = j <;> by_cases b : k = l <;> simp [firstLeg, Matrix.one_apply, a, b]

omit [Fintype J] [Nonempty J] in
theorem secondLeg_one : secondLeg (1 : MX) = 1 := by
  apply Matrix.ext
  rintro ⟨i,k⟩ ⟨j,l⟩
  by_cases a : i = j <;> by_cases b : k = l <;>
    simp [secondLeg, Matrix.one_apply, a, b]

omit [Nonempty J] in
theorem couple_one : couple (1 : MX) = 1 := by
  rw [couple, firstLeg_one, secondLeg_one, mul_one]

omit [Nonempty J] in
theorem couple_action (A : G →* MX) (g : G) : couple (A g) = pairAction A g := by
  apply Matrix.ext
  rintro ⟨i,k⟩ ⟨j,l⟩
  change (firstLeg (A g) * secondLeg (A g)) (i,k) (j,l) = A g i j * conj (A g k l)
  rw [Matrix.mul_apply, Finset.sum_eq_single (j,k)]
  · simp [firstLeg, secondLeg]
  · rintro ⟨a,b⟩ _ ne
    by_cases h : a = j
    · subst a
      have hb : k ≠ b := fun e => ne (by rw [e])
      simp [firstLeg, hb]
    · simp [secondLeg, h]
  · exact fun h => (h (Finset.mem_univ _)).elim

omit [Nonempty J] in
theorem readPair_action (A : G →* MX)
    (ones : ∀ g, (A g).mulVec (fun _ => (1 : ℂ)) = fun _ => 1) (g : G) :
    readPair (pairAction A g) = A g := by
  apply Matrix.ext
  intro i j
  exact Local.read_row A ones g i j i

omit [DecidableEq J] [Nonempty J] in
theorem linear_post {I : Type} [Fintype I]
    (L : Matrix I I ℂ →ₗ[ℝ] MX) {γ : ℝ → Matrix I I ℂ} {X : Matrix I I ℂ}
    (dγ : HasDerivAt γ X 0) : HasDerivAt (fun t => L (γ t)) (L X) 0 := by
  let : FiniteDimensional ℝ (Matrix I I ℂ) := FiniteDimensional.trans ℝ ℂ _
  exact HasFDerivAt.comp_hasDerivAt 0 (LinearMap.toContinuousLinearMap L).hasFDerivAt dγ

omit [Nonempty J] in
theorem couple_post {γ : ℝ → MX} {X : MX}
    (base : γ 0 = 1) (dγ : HasDerivAt γ X 0) :
    HasDerivAt (fun t => couple (γ t)) (pushPair X) 0 := by
  have dh := (linear_post firstLeg dγ).mul (linear_post secondLeg dγ)
  change HasDerivAt (fun t => couple (γ t))
    (firstLeg X * secondLeg (γ 0) + firstLeg (γ 0) * secondLeg X) 0 at dh
  rw [base, firstLeg_one, secondLeg_one, mul_one, one_mul] at dh
  exact dh

end Butson.TensorScale.Micro
