module

public import PSEval

/-! Bilinear rank and the two blocks of mixed terms in a cubic on a sum. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n : ℕ}

private def Mixed (u : V n → V n → F) : Prop :=
  ∃ (r s : V n → F) (P Q : V n → V n), ∀ x y,
    u x y = r x + s y + (x ⬝ᵥ Q y + P x ⬝ᵥ y)

private theorem mixed_sum {ι : Type} (t : Finset ι) (u : ι → V n → V n → F)
    (h : ∀ i ∈ t, Mixed (u i)) : Mixed (fun x y => ∑ i ∈ t, u i x y) := by
  unfold Mixed at *
  choose! r s P Q h using h
  refine ⟨fun x => ∑ i ∈ t, r i x, fun y => ∑ i ∈ t, s i y,
    fun x => ∑ i ∈ t, P i x, fun y => ∑ i ∈ t, Q i y, fun x y => ?_⟩
  simp only [dotProduct_sum, sum_dotProduct, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi => h i hi x y

private theorem mixed_term (a : F) (u v : Finset (Fin n)) (h : u.card + v.card ≤ 3) :
    Mixed (fun x y => a * (mon x u * mon y v)) := by
  by_cases hu : u = ∅
  · exact ⟨0, fun y => a * mon y v, 0, 0, by simp [hu, mon]⟩
  by_cases hv : v = ∅
  · exact ⟨fun x => a * mon x u, 0, 0, 0, by simp [hv, mon]⟩
  have hu' := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hu)
  have hv' := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hv)
  rcases show u.card = 1 ∨ v.card = 1 by omega with h₁ | h₁
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h₁
    refine ⟨0, 0, 0, fun y => Pi.single i (a * mon y v), ?_⟩
    simp [mon, dotProduct_single, mul_left_comm]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h₁
    refine ⟨0, 0, fun x => Pi.single i (a * mon x u), 0, ?_⟩
    simp [mon, single_dotProduct, mul_assoc]

private theorem mixed_cubic (f : Coeff n 3) : Mixed (fun x y => eval f (x + y)) := by
  refine mixed_sum Finset.univ (fun t x y => f t * mon (x + y) t.val) ?_
  intro t _
  simp only [mon, Pi.add_apply, Finset.prod_add, Finset.mul_sum]
  refine mixed_sum t.val.powerset
    (fun u x y => f t * (mon x u * mon y (t.val \ u))) ?_
  intro u hu
  apply mixed_term
  rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp hu)]
  exact t.property

private theorem bilinear_dot (L : V n →ₗ[F] V n →ₗ[F] F) (x y : V n) :
    L x y = (fun i => L x (Pi.single i 1)) ⬝ᵥ y := by
  calc
    L x y = L x (∑ i, y i • Pi.single i 1) := congrArg (L x) (pi_eq_sum_univ' y)
    _ = _ := by simp [dotProduct, map_sum, mul_comm]

private theorem append_dot {r : ℕ} (a : V r) (b : V n) (c : V r) (d : V n) :
    Fin.append a b ⬝ᵥ Fin.append c d = a ⬝ᵥ c + b ⬝ᵥ d := by
  simp only [dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

/-- Append the coefficients of the linear functional `L x` to the first factor
and the coordinates of `y` to the second. -/
theorem bilinear_rank_of_factors {r : ℕ} (U W : V n → V r) (L : V n →ₗ[F] V n →ₗ[F] F) :
    TableRankAtMost (r + n) (fun x y => U x ⬝ᵥ W y + L x y) := by
  refine ⟨fun x => Fin.append (U x) (fun i => L x (Pi.single i 1)),
    fun y => Fin.append (W y) y, fun x y => ?_⟩
  dsimp only
  rw [append_dot, bilinear_dot L x y]

/-- A bilinear correction increases the binary rank bound by at most `n`. -/
theorem bilinear_rank : BilinearRank := by
  intro n r H L h
  obtain ⟨U, W, h⟩ := h
  simp_rw [h]
  exact bilinear_rank_of_factors U W L

/-- The two separate blocks retain one input each. This allows a character of
either feature map to be read off from a difference of rows or columns up to an affine term. -/
theorem cubic_blocks (f : Coeff n 3) (L : V n →ₗ[F] V n →ₗ[F] F) :
    ∃ (r s : V n → F) (P Q : V n → V n), ∀ x y,
      eval f (x + y) + L x y = r x + s y + (x ⬝ᵥ Q y + P x ⬝ᵥ y) := by
  obtain ⟨r, s, P, Q, h⟩ := mixed_cubic f
  refine ⟨r, s, fun x => P x + fun i => L x (Pi.single i 1), Q, fun x y => ?_⟩
  dsimp only at h ⊢
  rw [h, bilinear_dot L x y]
  simp only [add_dotProduct, add_assoc]

/-- Two binary words of length `2n` represent the mixed phase of a cubic with a bilinear
perturbation. The two remaining terms depend on just one input each. -/
theorem cubic_features (f : Coeff n 3) (L : V n →ₗ[F] V n →ₗ[F] F) :
    ∃ (r s : V n → F) (φ ψ : V n → V (n + n)), ∀ x y,
      eval f (x + y) + L x y = r x + s y + φ x ⬝ᵥ ψ y := by
  obtain ⟨r, s, P, Q, h⟩ := cubic_blocks f L
  refine ⟨r, s, fun x => Fin.append x (P x), fun y => Fin.append (Q y) y, fun x y => ?_⟩
  rw [append_dot, h]

/-- After affine substitution, the two feature maps factor the mixed part of the cubic
sum table through `2k` coordinates. -/
theorem cubic_ceiling_of_features (he : EvalCompAffine) : CubicCeiling := by
  intro n k T f
  obtain ⟨g, hg⟩ := he f T
  obtain ⟨r, s, φ, ψ, h⟩ := cubic_features g 0
  refine ⟨fun x y => φ x ⬝ᵥ ψ y, r, s, ⟨φ, ψ, fun _ _ => rfl⟩, fun x y => ?_⟩
  rw [add_assoc, add_comm _ (r x + s y)]
  simpa only [hg, LinearMap.zero_apply, add_zero] using h x y

end PolynomialSums
