module

public import PSSeventhData
import Mathlib.LinearAlgebra.Matrix.Dual
import PSCubicProofsFeatures
import PSFourier

/-! Character sums and the rank obstruction to splitting a cubic sum table. -/

public section
noncomputable section
open Module
namespace PolynomialSums.Seventh

variable {n l r : ℕ}

/-- Comparing the columns at `w` and zero leaves a derivative with an affine twist. -/
private theorem mixed_character {g : V n → F} (h : DerivativeBound g)
    {L : V n →ₗ[F] V n →ₗ[F] F} {a b : V n → F} {P Q : V n → V n}
    (hm : ∀ x y, g (x + y) + L x y = a x + b y + (x ⬝ᵥ Q y + P x ⬝ᵥ y))
    (u w : V n) (hne : u ≠ 0 ∨ w ≠ 0) :
    (∑ x, bitSign (x ⬝ᵥ u + P x ⬝ᵥ w)) ^ 2 ≤ ((2 : ℝ) ^ (n / 2 + 2)) ^ 2 := by
  rcases eq_or_ne w 0 with rfl | hw
  · have hu : u ≠ 0 := by simpa using hne
    simp only [dotProduct_zero, add_zero, character_sum, ite_eq_right hu, zero_pow two_ne_zero]
    exact sq_nonneg _
  let M := L.flip w + (dotProductBilin F F).flip (Q w + Q 0 + u)
  have phase (x : V n) :
      x ⬝ᵥ u + P x ⬝ᵥ w = g (x + w) + g x + M x + (b w + b 0) := by
    have h₀ := hm x 0
    have hw' := hm x w
    simp only [add_zero, map_zero, dotProduct_zero] at h₀
    change _ = g (x + w) + g x + (L x w + x ⬝ᵥ (Q w + Q 0 + u)) + _
    rw [dotProduct_add, dotProduct_add]
    grind only
  simp_rw [phase]
  exact h w hw M (b w + b 0)

private def SmallCharacters (φ : V n → V (n + n)) : Prop :=
  ∀ t : V (n + n), t ≠ 0 → (∑ x, bitSign (φ x ⬝ᵥ t)) ^ 2 ≤ ((2 : ℝ) ^ (n / 2 + 2)) ^ 2

/-- A nonzero frequency has a nonzero coordinate in at least one block. -/
private theorem append_characters {P Q : V n → V n}
    (h : ∀ u w : V n, u ≠ 0 ∨ w ≠ 0 →
      (∑ x, bitSign (P x ⬝ᵥ u + Q x ⬝ᵥ w)) ^ 2 ≤ ((2 : ℝ) ^ (n / 2 + 2)) ^ 2) :
    SmallCharacters (fun x => Fin.append (P x) (Q x)) := by
  intro t ht
  let u : V n := fun i => t (Fin.castAdd n i)
  let w : V n := fun i => t (Fin.natAdd n i)
  have hne : u ≠ 0 ∨ w ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ht
    induction i using Fin.addCases with
    | left i => exact Or.inl (fun e => hi (congrFun e i))
    | right i => exact Or.inr (fun e => hi (congrFun e i))
  simpa only [dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right] using h u w hne

/-- The unnormalised Fourier bound on the first graph, for any bilinear term. -/
theorem graph_character {g : V n → F} (h : DerivativeBound g)
    {L : V n →ₗ[F] V n →ₗ[F] F} {a b : V n → F} {P Q : V n → V n}
    (hm : ∀ x y, g (x + y) + L x y = a x + b y + (x ⬝ᵥ Q y + P x ⬝ᵥ y)) :
    ∀ t : V (n + n), t ≠ 0 →
      (∑ x, bitSign (Fin.append x (P x) ⬝ᵥ t)) ^ 2 ≤ ((2 : ℝ) ^ (n / 2 + 2)) ^ 2 :=
  append_characters (P := id) (Q := P) (mixed_character h hm)

/-- Projection forgets the rank factors and cannot increase the dimension. -/
private theorem enlarged_dimension (span : SpanBound n l) {φ : V n → V (n + n)}
    (hφ : SmallCharacters φ) (R : V n → V r) {A : Finset (V n)} (hA : 2 ^ l ≤ A.card)
    (x₀ : V n) (U : Submodule F (V (n + n + r)))
    (hU : ∀ x ∈ A, Fin.append (φ x) (R x) - Fin.append (φ x₀) (R x₀) ∈ U) :
    n + l ≤ finrank F U := by
  let π : V (n + n + r) →ₗ[F] V (n + n) := LinearMap.funLeft F F (Fin.castAdd r)
  have left (x : V n) : π (Fin.append (φ x) (R x)) = φ x :=
    funext (Fin.append_left _ _)
  refine (span φ hφ A (φ x₀) (U.map π) hA ?_).trans (Submodule.finrank_map_le π U)
  exact fun x hx => ⟨_, hU x hx, by rw [map_sub, left, left]⟩

/-- If the dot product separates, row differences annihilate the span of column differences. -/
private theorem rank_of_separation (span : SpanBound n l) {φ ψ : V n → V (n + n)}
    (hφ : SmallCharacters φ) (hψ : SmallCharacters ψ) (R S : V n → V r)
    {A B : Finset (V n)} (hA : 2 ^ l ≤ A.card) (hB : 2 ^ l ≤ B.card) (c d : V n → F)
    (hs : ∀ x ∈ A, ∀ y ∈ B,
      Fin.append (φ x) (R x) ⬝ᵥ Fin.append (ψ y) (S y) = c x + d y) :
    2 * l ≤ r := by
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp ((Nat.two_pow_pos l).trans_le hA)
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp ((Nat.two_pow_pos l).trans_le hB)
  let X (x : V n) := Fin.append (φ x) (R x)
  let Y (y : V n) := Fin.append (ψ y) (S y)
  change ∀ x ∈ A, ∀ y ∈ B, X x ⬝ᵥ Y y = c x + d y at hs
  let U := Submodule.span F (Set.range fun y : B => Y y - Y y₀)
  let W := U.dualAnnihilator.map (dotProductEquiv F (Fin (n + n + r))).symm.toLinearMap
  have hU : n + l ≤ finrank F U :=
    enlarged_dimension span hψ S hB y₀ U fun y hy => Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩
  have hW : n + l ≤ finrank F W := by
    apply enlarged_dimension span hφ R hA x₀ W
    intro x hx
    dsimp only [W, U]
    rw [Submodule.mem_map_equiv, ← SetLike.mem_coe, Submodule.coe_dualAnnihilator_span]
    rintro _ ⟨y, rfl⟩
    change (X x - X x₀) ⬝ᵥ (Y y - Y y₀) = 0
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hs x hx y y.property, hs x hx y₀ hy₀,
      hs x₀ hx₀ y y.property, hs x₀ hx₀ y₀ hy₀, add_sub_add_left_eq_sub,
      add_sub_add_left_eq_sub, sub_self]
  have dim : finrank F U + finrank F W = n + n + r := by
    dsimp only [W]
    rw [LinearEquiv.finrank_map_eq, Subspace.finrank_add_finrank_dualAnnihilator_eq,
      finrank_pi, Fintype.card_fin]
  omega

/-- A correction of rank below twice the side entropy cannot split the sum table. -/
theorem no_split {n l r : ℕ} (f : Coeff n 3)
    (span : SpanBound n l) (h : DerivativeBound (eval f)) (hr : r < 2 * l)
    (H : V n → V n → F) (hH : TableRankAtMost r H) :
    ¬ Splits l (fun x y => eval f (x + y) + H x y) := by
  rintro ⟨A, B, L, c, d, hA, hB, hs⟩
  obtain ⟨a, b, P, Q, hm⟩ := cubic_blocks f L
  obtain ⟨R, S, hRS⟩ := hH
  have hφ : SmallCharacters (fun x => Fin.append x (P x)) :=
    graph_character h hm
  have hψ : SmallCharacters (fun y => Fin.append (Q y) y) := by
    -- Apply the same column comparison to the transposed table.
    have transposed (x y : V n) :
        eval f (x + y) + L.flip x y = b x + a y + (x ⬝ᵥ P y + Q x ⬝ᵥ y) := by
      rw [LinearMap.flip_apply, add_comm x y, hm, add_comm (a y), dotProduct_comm y,
        dotProduct_comm (P y), add_comm (Q x ⬝ᵥ y)]
    apply append_characters (P := Q) (Q := id)
    intro u w hne
    simpa only [id_eq, add_comm (Q _ ⬝ᵥ u)] using mixed_character h transposed w u hne.symm
  apply hr.not_ge
  refine rank_of_separation span hφ hψ R S hA hB (fun x => a x + c x) (fun y => b y + d y) ?_
  intro x hx y hy
  calc
    _ = (x ⬝ᵥ Q y + P x ⬝ᵥ y) + H x y := by
      rw [hRS]
      simp only [dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    _ = _ := by
      have he := hm x y
      have split_eq := hs x hx y hy
      grind only

end PolynomialSums.Seventh
