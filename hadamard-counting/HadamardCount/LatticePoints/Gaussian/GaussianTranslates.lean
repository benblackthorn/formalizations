/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The translate comparison of Regev and Stephens-Davidowitz

For an additive map `L` from integer vectors, `latticeGaussianMass L a x` is the Gaussian
mass `∑_u e^{-a‖L u + x‖²}` of a translate. The map `(p, q) ↦ (p + q, p - q)` is a bijection
onto the pairs of integer vectors with the same residues modulo 2. So the product of the
masses at `x` and at `y` is a sum, over the parity classes `c`, of products of the masses
over `c` at precision `a/2` at `x + y` and at `x - y`. If the integer vectors have finitely
many coordinates and every mass over a parity class is finite, Cauchy–Schwarz gives
`(G(x)G(y))² ≤ G(0)² G(x + y) G(x - y)` for the real masses.
-/

public section

noncomputable section
open scoped BigOperators ENNReal InnerProductSpace

namespace HadamardCount.LatticePoints

variable {σ E : Type*}

/-- Integer vectors indexed by `σ`. -/
abbrev IntegerVector (σ : Type*) := σ → ℤ
/-- Residues modulo 2 of integer vectors indexed by `σ`. -/
abbrev Parity (σ : Type*) := σ → Fin 2

/-- The residues modulo 2 of an integer vector. -/
@[expose]
def parity (a : IntegerVector σ) : Parity σ := fun k => ⟨(a k % 2).toNat, by omega⟩

private lemma parity_eq_iff (a b : IntegerVector σ) :
    parity a = parity b ↔ ∀ k, a k % 2 = b k % 2 := by
  constructor
  · intro h k
    have hz := congrArg (fun z : Parity σ => (z k).val) h
    change (a k % 2).toNat = (b k % 2).toNat at hz
    omega
  · intro h
    funext k
    exact Fin.ext (congrArg Int.toNat (h k))

private abbrev Same (σ : Type*) :=
    {p : IntegerVector σ × IntegerVector σ // parity p.1 = parity p.2}
/-- The integer vectors with residues `c` modulo 2. -/
abbrev ParityClass (c : Parity σ) := {u : IntegerVector σ // parity u = c}

private def pairSameEquiv : IntegerVector σ × IntegerVector σ ≃ Same σ where
  toFun p := ⟨(p.1+p.2,p.1-p.2), (parity_eq_iff _ _).mpr (fun k => by
    change (p.1 k + p.2 k)%2 = (p.1 k-p.2 k)%2
    omega)⟩
  invFun p := (fun k => (p.1.1 k+p.1.2 k)/2, fun k => (p.1.1 k-p.1.2 k)/2)
  left_inv p := by
    apply Prod.ext <;> funext k
    · change ((p.1 k+p.2 k)+(p.1 k-p.2 k))/2=p.1 k; omega
    · change ((p.1 k+p.2 k)-(p.1 k-p.2 k))/2=p.2 k; omega
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> funext k <;> have h := (parity_eq_iff _ _).mp p.2 k
    · change (p.1.1 k+p.1.2 k)/2 + (p.1.1 k-p.1.2 k)/2 = p.1.1 k; omega
    · change (p.1.1 k+p.1.2 k)/2 - (p.1.1 k-p.1.2 k)/2 = p.1.2 k; omega

private def sameSigmaEquiv : Same σ ≃ Σ c : Parity σ, ParityClass c × ParityClass c where
  toFun p := ⟨parity p.1.1, ⟨p.1.1,rfl⟩, ⟨p.1.2,p.2.symm⟩⟩
  invFun p := ⟨(p.2.1.1,p.2.2.1), p.2.1.2.trans p.2.2.2.symm⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨c,⟨u,hu⟩,⟨v,hv⟩⟩
    subst c
    rfl

section Normed
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The positive Gaussian weight `exp(-a‖x‖²)` as an extended nonnegative real. -/
@[expose]
def gaussianWeight (a : ℝ) (x : E) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-a*‖x‖^2))

/-- The Gaussian mass `∑_u e^{-a‖L u + x‖²}` over all integer vectors `u`; a value of `L u`
that repeats counts with multiplicity. -/
@[expose]
def latticeGaussianMass (L : (σ → ℤ) →+ E) (a : ℝ) (x : E) : ℝ≥0∞ :=
  ∑' u, gaussianWeight a (L u + x)

/-- The Gaussian mass at precision `a/2` over the integer vectors with residues `c` modulo 2. -/
@[expose]
def latticeHalfGaussianMass (L : (σ → ℤ) →+ E) (a : ℝ) (c : σ → Fin 2) (x : E) : ℝ≥0∞ :=
  ∑' u : ParityClass c, gaussianWeight (a/2) (L u.1 + x)

private lemma gaussian_sum_sub (a : ℝ) (u v : E) :
    gaussianWeight a u * gaussianWeight a v =
      gaussianWeight (a/2) (u+v) * gaussianWeight (a/2) (u-v) := by
  unfold gaussianWeight
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (Real.exp_nonneg _),
    ← Real.exp_add, ← Real.exp_add]
  congr 2
  have h := parallelogram_law_with_norm ℝ u v
  nlinarith [congrArg (fun t : ℝ => a*t) h]

/-- `G(x)G(y) = ∑_c G_c(x + y) G_c(x - y)`, where `G_c` is the mass at precision `a/2` over
the parity class `c`. The sums are in the extended nonnegative reals. -/
theorem gaussian_parity_reindex (L : (σ → ℤ) →+ E) (a : ℝ) (x y : E) :
    latticeGaussianMass L a x * latticeGaussianMass L a y =
    ∑' c : σ → Fin 2,
      latticeHalfGaussianMass L a c (x+y) * latticeHalfGaussianMass L a c (x-y) := by
  let e : IntegerVector σ × IntegerVector σ ≃ Σ c : Parity σ, ParityClass c × ParityClass c :=
    pairSameEquiv.trans sameSigmaEquiv
  let F : (Σ c : Parity σ, ParityClass c × ParityClass c) → ℝ≥0∞ := fun s =>
    gaussianWeight (a/2) (L s.2.1.1+(x+y)) * gaussianWeight (a/2) (L s.2.2.1+(x-y))
  have hre (p : IntegerVector σ × IntegerVector σ) :
      gaussianWeight a (L p.1+x)*gaussianWeight a (L p.2+y) = F (e p) := by
    change _ = gaussianWeight (a/2) (L (p.1+p.2)+(x+y)) * gaussianWeight (a/2) (L (p.1-p.2)+(x-y))
    rw [gaussian_sum_sub, map_add, map_sub]
    congr 2 <;> abel
  calc
    _ = ∑' p : IntegerVector σ × IntegerVector σ,
      gaussianWeight a (L p.1+x)*gaussianWeight a (L p.2+y) := by
      rw [tsum_prod']
      simp only [latticeGaussianMass, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ = ∑' s, F s := (tsum_congr hre).trans (e.tsum_eq F)
    _ = _ := by
      rw [tsum_sigma']
      apply tsum_congr
      intro c
      rw [tsum_prod']
      simp only [F, latticeHalfGaussianMass, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

/-- For finitely many integer coordinates, if every mass over a parity class is finite,
then `(G(x)G(y))² ≤ G(0)² G(x + y) G(x - y)` for the real Gaussian masses. -/
theorem gaussian_translate_comparison_sq [Fintype σ]
    (L : (σ → ℤ) →+ E) (a : ℝ)
    (hfin : ∀ c x, latticeHalfGaussianMass L a c x ≠ ⊤) (x y : E) :
    ((latticeGaussianMass L a x).toReal * (latticeGaussianMass L a y).toReal)^2 ≤
      (latticeGaussianMass L a 0).toReal^2 *
      ((latticeGaussianMass L a (x+y)).toReal * (latticeGaussianMass L a (x-y)).toReal) := by
  classical
  let t (z : E) := (latticeGaussianMass L a z).toReal
  let b (c : σ → Fin 2) (z : E) := (latticeHalfGaussianMass L a c z).toReal
  have hid (s z : E) : t s * t z = ∑ c, b c (s+z)*b c (s-z) := by
    have he := congrArg ENNReal.toReal (gaussian_parity_reindex L a s z)
    rw [tsum_fintype,
      ENNReal.toReal_sum (fun c _ => ENNReal.mul_ne_top (hfin c _) (hfin c _))] at he
    simpa only [t,b,ENNReal.toReal_mul] using he
  have hn (s : E) : (∑ c, (b c s)^2) = t s*t 0 := by
    simpa only [add_zero, sub_zero, sq] using (hid s 0).symm
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c => b c (x+y)) (fun c => b c (x-y))
  rw [← hid, hn, hn] at hCS
  change (t x * t y)^2 ≤ (t 0)^2*(t (x+y)*t (x-y))
  linarith

end Normed
end HadamardCount.LatticePoints
