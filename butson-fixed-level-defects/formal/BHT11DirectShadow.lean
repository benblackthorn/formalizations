module

public import BHT11DirectGround
public import Mathlib.Algebra.Algebra.Rat

import BHT11DirectShortTrace
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

noncomputable section
namespace BHT11Direct.Small
open scoped Classical
open scoped ComplexConjugate
open BHT11Levels BHT11Direct.Ground

theorem compatible (x : ℚ) :
    Complex.ofRealHom (Rat.castHom ℝ x) = Rat.castHom ℂ x :=
  (RingHom.map_rat_algebraMap (Complex.ofRealHom.comp (Rat.castHom ℝ)) x).trans
    (RingHom.map_rat_algebraMap (Rat.castHom ℂ) x).symm

theorem over_rat (φ : ℝ →ₗ[ℚ] ℚ) (a : ℚ) (x : ℝ) :
    φ (Rat.castHom ℝ a * x) = a * φ x := by
  change φ (a • x) = a • φ x
  exact map_smul φ a x

variable {I : Type} [Fintype I] {q : ℕ}

/-- Evaluate a complex linear combination on a real vector by extending its coordinates. -/
private def eval (c : I → ℂ) (x : I → ℝ) : ℂ := ∑ j, c j * Complex.ofRealHom (x j)

private theorem expand (c : I → ℂ) (x : I → ℝ) (k : I) (a : I → ℚ)
    (ha : ∀ j, c j * conj (c k) + conj (c j * conj (c k)) = Rat.castHom ℂ (a j)) :
    conj (c k) * eval c x + c k * conj (eval c x) =
      Complex.ofRealHom (∑ j, Rat.castHom ℝ (a j) * x j) := by
  have fix (v : ℝ) : conj (Complex.ofRealHom v) = Complex.ofRealHom v := by
    change conj (v : ℂ) = (v : ℂ)
    simp
  unfold eval
  rw [map_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have inv : conj (conj (c k)) = c k := by simp
  rw [map_mul,map_mul,fix,compatible,← ha,map_mul,inv]
  ring

private theorem resolve (c : I → ℂ) (x : I → ℝ)
    (h : ∀ k, conj (c k) * eval c x + c k * conj (eval c x) = 0) :
    eval c x = 0 := by
  let z := eval c x
  have back : (∑ j, conj (c j) * Complex.ofRealHom (x j)) = conj z := by
    have fix (v : ℝ) : conj (Complex.ofRealHom v) = Complex.ofRealHom v := by
      change conj (v : ℂ) = (v : ℂ)
      simp
    simp only [z,eval,map_sum,map_mul,fix]
  have e : 2 * (z * conj z) = 0 := by
    calc
      _ = z * (∑ j, conj (c j) * Complex.ofRealHom (x j)) +
          conj z * (∑ j, c j * Complex.ofRealHom (x j)) := by
            rw [back]
            change 2 * (z * conj z) = z * conj z + conj z * z
            ring
      _ = ∑ j, (conj (c j)*z + c j*conj z) * Complex.ofRealHom (x j) := by
            rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by simp only [z,h,zero_mul,Finset.sum_const_zero]
  have prod := (mul_eq_zero.mp e).resolve_left (by norm_num)
  rcases mul_eq_zero.mp prod with hz | hz
  · exact hz
  · simpa [z] using congrArg (starRingEnd ℂ) hz

private theorem shadow (h : exceptional q) (c : I → ℂ)
    (hu : ∀ j, c j * conj (c j) = 1) (hp : ∀ j, c j ^ q = 1)
    (x : I → ℝ) (hx : eval c x = 0) (φ : ℝ →ₗ[ℚ] ℚ) :
    eval c (fun j => Rat.castHom ℝ (φ (x j))) = 0 := by
  apply resolve
  intro k
  have hit (j : I) := short_trace h _ (ratio_power (hp j) (hp k)) (ratio_unit (hu j) (hu k))
  let a (j : I) := Classical.choose (hit j)
  have form := fun j => (Classical.choose_spec (hit j)).2
  have orig : (∑ j, Rat.castHom ℝ (a j) * x j) = 0 := by
    apply Complex.ofRealHom.injective
    rw [← expand c x k a form,hx]
    simp
  have d := congrArg φ orig
  simp only [map_sum,map_zero,over_rat] at d
  rw [expand c _ k a form]
  have p := congrArg (Rat.castHom ℝ) d
  simp only [map_sum,map_mul,map_zero] at p
  rw [p,map_zero]

theorem project (h : exceptional q) (A : Matrix I I ℂ)
    (power : ∀ i j, A i j ^ q = 1) (unit : ∀ i j, A i j * conj (A i j) = 1)
    (X : ↥(kernel Complex.ofRealHom A)) (φ : ℝ →ₗ[ℚ] ℚ) :
    (Matrix.of fun i j => φ (X.val i j)) ∈ kernel (Rat.castHom ℂ) A := by
  intro i t ne
  let c (j : I) := A i j * conj (A t j)
  let x (j : I) := X.val i j - X.val t j
  have hx : eval c x = 0 := by
    simpa only [eval,c,x,test,map_sub] using X.property i t ne
  have e := shadow h c (fun j => ratio_unit (unit i j) (unit t j))
    (fun j => ratio_power (power i j) (power t j)) x hx φ
  simpa only [eval,c,x,test,map_sub,compatible,Matrix.of_apply] using e

end BHT11Direct.Small
