/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Data.Sym.Card
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Bessel bounds for polynomial approximation

If vectors in a finite-dimensional subspace approximate an orthonormal family in
squared norm with error at most one half, the family has size at most twice the
dimension. The polynomial space gives a binomial bound on that dimension.
-/

public section

open scoped BigOperators InnerProductSpace
open Module

namespace HadamardCount.LatticePoints

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [Fintype ι]

/-- If each member of an orthonormal family is within squared distance `ε` of a point of
the subspace `V`, the size of the family times `1 - ε` is at most the dimension of `V`.
The scalars are `ℝ` or `ℂ`. -/
theorem orthonormal_card_mul_one_sub_le_finrank
    (V : Submodule 𝕜 E) [FiniteDimensional 𝕜 V]
    (u : ι → E) (hu : Orthonormal 𝕜 u) (v : ι → V) (ε : ℝ)
    (herr : ∀ i, ‖u i - (v i : E)‖ ^ 2 ≤ ε) :
    (Fintype.card ι : ℝ) * (1 - ε) ≤ (finrank 𝕜 V : ℝ) := by
  classical
  let b := stdOrthonormalBasis 𝕜 V
  have hproj (i : ι) : 1 - ε ≤ ‖V.orthogonalProjectionOnto (u i)‖ ^ 2 := by
    have hmin : ‖u i - (V.orthogonalProjectionOnto (u i) : E)‖ ≤ ‖u i - (v i : E)‖ := by
      change ‖u i - V.starProjection (u i)‖ ≤ ‖u i - (v i : E)‖
      rw [Submodule.starProjection_minimal]
      exact ciInf_le ⟨0, fun _ ⟨j, hj⟩ => hj ▸ norm_nonneg _⟩ (v i)
    have herr' := (pow_le_pow_left₀ (norm_nonneg _) hmin 2).trans (herr i)
    have hp := V.norm_sq_eq_add_norm_sq_projection (u i)
    have hn : ‖(Vᗮ.orthogonalProjectionOnto (u i) : E)‖ =
        ‖u i - (V.orthogonalProjectionOnto (u i) : E)‖ := by
      change ‖Vᗮ.starProjection (u i)‖ = ‖u i - V.starProjection (u i)‖
      rw [Submodule.starProjection_orthogonal_val]
    rw [hu.norm_eq_one, one_pow] at hp
    change 1 = ‖V.orthogonalProjectionOnto (u i)‖ ^ 2 +
      ‖(Vᗮ.orthogonalProjectionOnto (u i) : E)‖ ^ 2 at hp
    rw [hn] at hp
    linarith only [herr', hp]
  have hs (i : ι) :
      ‖V.orthogonalProjectionOnto (u i)‖ ^ 2 =
        ∑ j, ‖⟪u i, (b j : E)⟫_𝕜‖ ^ 2 := by
    rw [← b.sum_sq_norm_inner_right]
    apply Finset.sum_congr rfl
    intro j _
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    simp only [← inner_conj_symm (u i), RCLike.norm_conj]
  calc
    (Fintype.card ι : ℝ) * (1 - ε) = ∑ _ : ι, (1 - ε) := by simp [mul_sub]
    _ ≤ ∑ i, ‖V.orthogonalProjectionOnto (u i)‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => hproj i
    _ = ∑ j, ∑ i, ‖⟪u i, (b j : E)⟫_𝕜‖ ^ 2 := by
      simp only [hs]
      exact Finset.sum_comm
    _ ≤ ∑ j, ‖(b j : E)‖ ^ 2 :=
      Finset.sum_le_sum fun j _ => hu.sum_inner_products_le (b j : E)
    _ = (finrank 𝕜 V : ℝ) := by
      have hb (j : Fin (finrank 𝕜 V)) : ‖(b j : E)‖ = 1 := b.orthonormal.norm_eq_one j
      simp [hb]

/-- At squared distance at most `1/2`, the family has at most twice as many members as
the dimension of `V`: the factor two of Proposition 2.3. -/
theorem orthonormal_card_le_two_finrank
    (V : Submodule 𝕜 E) [FiniteDimensional 𝕜 V]
    (u : ι → E) (hu : Orthonormal 𝕜 u) (v : ι → V)
    (herr : ∀ i, ‖u i - (v i : E)‖ ^ 2 ≤ (1 / 2 : ℝ)) :
    Fintype.card ι ≤ 2 * finrank 𝕜 V := by
  have h := orthonormal_card_mul_one_sub_le_finrank V u hu v (1 / 2) herr
  have h' : (Fintype.card ι : ℝ) ≤ 2 * (finrank 𝕜 V : ℝ) := by linarith only [h]
  exact_mod_cast h'

section PolynomialDegree

variable {σ : Type*} [Fintype σ]

/-- An exponent vector of total degree at most `d` maps injectively to a multiset of
exactly `d` elements, drawn from the variables and one extra symbol. -/
private noncomputable def exponentPadding (d : ℕ) :
    {m : σ →₀ ℕ // m.sum (fun _ a => a) ≤ d} ↪ Sym (Option σ) d := by
  classical
  let pad (m : σ →₀ ℕ) :=
    m.toMultiset.map some + Multiset.replicate (d - m.toMultiset.card) none
  have hcard (m : {m : σ →₀ ℕ // m.sum (fun _ a => a) ≤ d}) :
      (pad m.1).card = d := by
    rw [show pad m.1 = m.1.toMultiset.map some
      + Multiset.replicate (d - m.1.toMultiset.card) none from rfl,
      Multiset.card_add, Multiset.card_map, Multiset.card_replicate,
      Nat.add_sub_of_le]
    rw [Finsupp.card_toMultiset]
    exact m.2
  refine ⟨fun m => ⟨pad m.1, hcard m⟩, ?_⟩
  intro x y h
  apply Subtype.ext
  ext j
  have hc : pad x.1 = pad y.1 :=
    congrArg (fun w : Sym (Option σ) d => w.1) h
  have hcount := congrArg (fun M : Multiset (Option σ) => M.count (some j)) hc
  have hn : (none : Option σ) ≠ some j := by simp
  have hs : Function.Injective (some : σ → Option σ) := Option.some_injective σ
  simpa only [pad, Multiset.count_add, Multiset.count_replicate, hn,
    ite_false, add_zero, Multiset.count_map_eq_count' some _ hs,
    Finsupp.count_toMultiset] using hcount

/-- The polynomials of total degree at most `d` in `|σ|` variables form a space of
dimension at most `binom(|σ| + d, d)`. -/
theorem degree_polynomials_finrank_le_choose (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) :
    finrank 𝕜 (MvPolynomial.restrictTotalDegree σ 𝕜 d) ≤
      Nat.choose (Fintype.card σ + d) d := by
  classical
  let A : Set (σ →₀ ℕ) := {m | m.sum (fun _ a => a) ≤ d}
  let f : A ↪ Sym (Option σ) d := exponentPadding d
  let : Fintype A := Fintype.ofInjective f f.injective
  calc
    finrank 𝕜 (MvPolynomial.restrictTotalDegree σ 𝕜 d) = Fintype.card A :=
      Module.finrank_eq_card_basis (MvPolynomial.basisRestrictSupport 𝕜 A)
    _ ≤ Fintype.card (Sym (Option σ) d) := Fintype.card_le_of_injective f f.injective
    _ = Nat.choose (Fintype.card σ + d) d := by
      rw [Sym.card_sym_eq_choose, Fintype.card_option]
      congr 1
      omega

/-- If each member of an orthonormal family is within squared distance `1/2` of the image
of a polynomial of total degree at most `d`, the family has at most
`2 binom(|σ| + d, d)` members. -/
theorem orthonormal_card_le_two_choose_of_polynomials (d : ℕ)
    (ev : MvPolynomial.restrictTotalDegree σ 𝕜 d →ₗ[𝕜] E)
    (u : ι → E) (hu : Orthonormal 𝕜 u)
    (v : ι → MvPolynomial.restrictTotalDegree σ 𝕜 d)
    (herr : ∀ i, ‖u i - ev (v i)‖ ^ 2 ≤ (1 / 2 : ℝ)) :
    Fintype.card ι ≤ 2 * Nat.choose (Fintype.card σ + d) d := by
  let W := LinearMap.range ev
  let v' (i : ι) : W := ⟨ev (v i), ⟨v i, rfl⟩⟩
  have h := orthonormal_card_le_two_finrank W u hu v' herr
  exact h.trans <| Nat.mul_le_mul_left 2 <|
    ev.finrank_range_le.trans (degree_polynomials_finrank_le_choose (σ := σ) 𝕜 d)

end PolynomialDegree

end HadamardCount.LatticePoints
