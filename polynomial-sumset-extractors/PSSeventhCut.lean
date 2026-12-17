module

public import PSSeventhData
import Mathlib.FieldTheory.Finiteness

/-! A split on a subspace where one derivative of a cubic is affine. -/

public section
noncomputable section
namespace PolynomialSums.Seventh

variable {n l : ℕ}

/-- Project along `w` onto the kernel of `a` in `U` and give the projection `l - 1` coordinates. -/
private theorem projection_coordinates (U : Submodule F (V n)) (hd : Module.finrank F U = l)
    (w : V n) (hu : w ∈ U) (a : V n →ₗ[F] F) (hw : a w = 1) :
    ∃ (π : V n →ₗ[F] V (l - 1)) (T : V (l - 1) →ₗ[F] V n),
      ∀ x ∈ U, T (π x) = x + a x • w := by
  let v : U := ⟨w, hu⟩
  let b := a.domRestrict U
  have hv : b v = 1 := hw
  have hb : b ≠ 0 := by
    intro h
    exact zero_ne_one ((LinearMap.congr_fun h v).symm.trans hv)
  have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hb
  rw [hd] at hdim
  have : Module.Free F (LinearMap.ker b) := Module.Free.of_divisionRing F (LinearMap.ker b)
  let e : LinearMap.ker b ≃ₗ[F] V (l - 1) :=
    (Module.finBasisOfFinrankEq F (LinearMap.ker b) (n := l - 1) (by omega)).equivFun
  let p : U →ₗ[F] U := LinearMap.id + b.smulRight v
  have hp (x : U) : p x ∈ LinearMap.ker b := by
    change b (x + b x • v) = 0
    rw [map_add, map_smul, hv, smul_eq_mul, mul_one, CharTwo.add_self_eq_zero]
  let q := p.codRestrict (LinearMap.ker b) hp
  obtain ⟨π, hπ⟩ := (e.toLinearMap.comp q).exists_extend
  let ι := U.subtype.comp (LinearMap.ker b).subtype
  refine ⟨π, ι.comp e.symm.toLinearMap, fun x hx => ?_⟩
  have hcoord : π x = e (q ⟨x, hx⟩) := LinearMap.congr_fun hπ ⟨x, hx⟩
  rw [hcoord]
  exact congrArg ι (e.symm_apply_apply (q ⟨x, hx⟩))

/-- The centered derivative extends to a linear form. The bit `a x` selects the translate. -/
private theorem affine_correction (g : V n → F) (U : Submodule F (V n)) (w : V n)
    (ha : ∀ u ∈ U, ∀ x ∈ U, second g w u x = second g w u 0) (a : V n →ₗ[F] F) :
    ∃ (μ : V n →ₗ[F] F) (c : F), ∀ x ∈ U, g x = g (x + a x • w) + a x * (μ x + c) := by
  have binary : ∀ t : F, t = 0 ∨ t = 1 := by decide
  let d (x : V n) := g (x + w) + g x
  let m : U →ₗ[F] F :=
    { toFun := fun x => d x + d 0
      map_add' := by
        intro x y
        have h : d (x.val + y.val) + d x = d y + d 0 := by
          simpa only [d, second, zero_add, add_assoc] using ha y y.property x x.property
        rw [Submodule.coe_add, CharTwo.add_eq_iff_eq_add.mp h]
        ac_rfl
      map_smul' := by
        intro t x
        rcases binary t with rfl | rfl <;> simp [CharTwo.add_self_eq_zero] }
  obtain ⟨μ, hμ⟩ := m.exists_extend
  refine ⟨μ, d 0, fun x hx => ?_⟩
  have he : μ x = d x + d 0 := LinearMap.congr_fun hμ ⟨x, hx⟩
  rw [he, CharTwo.add_cancel_right]
  rcases binary (a x) with h | h
  · rw [h, zero_smul, add_zero, zero_mul, add_zero]
  · rw [h, one_smul, one_mul]
    exact (CharTwo.add_cancel_left _ _).symm

/-- An affine derivative in a nonzero direction of `U` saves two rank coordinates
in a correction that splits the cubic on `U × U`. -/
theorem split_of_affine (h : CubicCeiling) {n l : ℕ} (f : Coeff n 3)
    (U : Submodule F (V n)) (hd : Module.finrank F U = l)
    (w : V n) (hw : w ≠ 0) (hu : w ∈ U)
    (ha : ∀ u ∈ U, ∀ x ∈ U, second (eval f) w u x = second (eval f) w u 0) :
    ∃ H : V n → V n → F, TableRankAtMost (2 * l - 2) H ∧
      Splits l (fun x y => eval f (x + y) + H x y) := by
  classical
  obtain ⟨a, haw⟩ := Module.Projective.exists_dual_eq_one F hw
  obtain ⟨π, T, hπ⟩ := projection_coordinates U hd w hu a haw
  obtain ⟨μ, c, hμ⟩ := affine_correction (eval f) U w ha a
  obtain ⟨H, r, s, ⟨P, Q, hH⟩, he⟩ := h n (l - 1) T.toAffineMap f
  let A := (U : Set (V n)).toFinset
  have hcard : A.card = 2 ^ l := by
    rw [Set.toFinset_card]
    change Fintype.card U = 2 ^ l
    rw [Module.card_eq_pow_finrank (K := F), hd, ZMod.card]
  -- Only the two cross terms of the product of a and μ need the bilinear form.
  refine ⟨fun x y => H (π x) (π y), ?_, A, A, a.smulRight μ + μ.smulRight a,
    fun x => r (π x) + a x * (μ x + c), fun y => s (π y) + a y * (μ y + c),
    hcard.ge, hcard.ge, ?_⟩
  · rw [show 2 * l - 2 = (l - 1) + (l - 1) by omega]
    exact ⟨P ∘ π, Q ∘ π, fun x y => hH (π x) (π y)⟩
  · intro x hx y hy
    have hxy := U.add_mem (Set.mem_toFinset.mp hx) (Set.mem_toFinset.mp hy)
    have hcut : eval f (T (π x + π y)) + H (π x) (π y) = r (π x) + s (π y) := by
      rw [← LinearMap.coe_toAffineMap, he, ← CharTwo.eq_add_iff_add_eq]
      ac_rfl
    dsimp only
    rw [hμ _ hxy, ← hπ _ hxy, map_add π, add_right_comm, hcut, map_add a, map_add μ]
    simp only [LinearMap.add_apply, LinearMap.smulRight_apply, LinearMap.smul_apply, smul_eq_mul]
    ring

end PolynomialSums.Seventh
