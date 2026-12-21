module

public import Mathlib.LinearAlgebra.Vandermonde
public import PEMateCost

public section
noncomputable section

/-! # Four corners of the rank comparison -/

section

namespace PolylogExtractors.Amplify

local notation "𝔽" => ZMod 2

variable {ι K : Type} [Field K] (E : Type) [AddCommGroup E] [Module K E] [Module 𝔽 E]

/-- Multiply each block by its own field element. -/
@[expose] def scales (z : ι → K) : (ι → E) →ₗ[𝔽] (ι → E) :=
  diagonal (fun i => mateScalar E (z i))

theorem scales_apply (z : ι → K) (x : ι → E) (i : ι) :
    scales E z x i = z i • x i := mateScalar_apply (z i) (x i)

theorem scales_add (a b : ι → K) : scales E (a + b) = scales E a + scales E b := by
  ext x i
  rw [LinearMap.add_apply, Pi.add_apply, scales_apply, scales_apply, scales_apply]
  exact add_smul (a i) (b i) (x i)

theorem scales_sub (a b : ι → K) : scales E (a - b) = scales E a - scales E b := by
  rw [eq_sub_iff_add_eq, ← scales_add, sub_add_cancel]

theorem scales_comp (a b : ι → K) :
    (scales E a).comp (scales E b) = scales E (a * b) := by
  ext x i
  exact (mul_smul (a i) (b i) (x i)).symm

theorem scales_invertible {z : ι → K} (hz : ∀ i, z i ≠ 0) :
    Function.Bijective (scales E z) := by
  have left : Function.LeftInverse (scales E z⁻¹) (scales E z) :=
    fun x => funext fun i => inv_smul_smul₀ (hz i) (x i)
  have right : Function.RightInverse (scales E z⁻¹) (scales E z) :=
    fun x => funext fun i => smul_inv_smul₀ (hz i) (x i)
  exact ⟨left.injective, right.surjective⟩

private theorem scales_div_cancel (a : ι → K) {b : ι → K} (hb : ∀ i, b i ≠ 0) :
    (scales E (a / b)).comp (scales E b) = scales E a := by
  rw [scales_comp, show a / b * b = a from funext fun i => div_mul_cancel₀ (a i) (hb i)]

private theorem scales_regular (z : ι → K) :
    ((scales E z).comp (scales E z⁻¹)).comp (scales E z) = scales E z := by
  have eq : z * z⁻¹ * z = z := funext fun i => mul_inv_mul_cancel (z i)
  rw [scales_comp, scales_comp, eq]

/-- The diagonal pseudoinverse is zero off the support. Either order of
composition with the original map gives the support projector. -/
private theorem scales_support [DecidableEq ι] {I : Finset ι}
    {z : ι → K} (hI : ∀ i, i ∈ I ↔ z i ≠ 0) :
    (scales E z⁻¹).comp (scales E z) = mask E I ∧
      (scales E z).comp (scales E z⁻¹) = mask E I := by
  rw [scales_comp, scales_comp, mul_comm z⁻¹, and_self]
  apply LinearMap.ext
  intro x
  funext i
  change (z i * (z i)⁻¹) • x i = if i ∈ I then x i else 0
  by_cases h : z i = 0
  · rw [ite_eq_right (fun hi => (hI i).mp hi h), h, zero_mul, zero_smul]
  · rw [ite_eq_left ((hI i).mpr h), mul_inv_cancel₀ h, one_smul]

variable {E} [Finite ι] [FiniteDimensional 𝔽 E] {r : ℕ}
  {P P' Q Q₀ : (ι → E) →ₗ[𝔽] (ι → E)} {G G' G₀ G₀' B B' B₀ B₀' : ι → K}

/-- Eliminate the common right map by clearing the two diagonal denominators. -/
private theorem corner_pair (hG' : ∀ i, G' i ≠ 0) (hB' : ∀ i, B' i ≠ 0)
    (h : Six.rk ((scales E B).comp Q - P.comp (scales E G)) ≤ r)
    (h' : Six.rk ((scales E B').comp Q - P'.comp (scales E G')) ≤ r) :
    Six.rk ((scales E (B / B')).comp P' - P.comp (scales E (G / G'))) ≤ r + r := by
  have eq : ((scales E (B / B')).comp P' - P.comp (scales E (G / G'))).comp (scales E G') =
      ((scales E B).comp Q - P.comp (scales E G)) -
        (scales E (B / B')).comp ((scales E B').comp Q - P'.comp (scales E G')) := by
    rw [LinearMap.sub_comp, LinearMap.comp_assoc, LinearMap.comp_assoc, scales_div_cancel E _ hG',
      LinearMap.comp_sub, ← LinearMap.comp_assoc Q, scales_div_cancel E _ hB',
      sub_sub_sub_cancel_left]
  rw [← Six.rk_comp_surj _ (scales_invertible E hG').2, eq]
  exact (Six.rk_sub _ _).trans (Nat.add_le_add h ((Six.rk_comp_right _ _).trans h'))

/-- The first two comparisons eliminate the right maps. The third eliminates the
second left map, so only the first left map remains in the four-corner word. -/
theorem four_corner_rank
    (hG : ∀ i, G i ≠ 0 ∧ G' i ≠ 0) (hG₀ : ∀ i, G₀ i ≠ 0 ∧ G₀' i ≠ 0)
    (hB : ∀ i, B i ≠ 0 ∧ B' i ≠ 0) (hB₀ : ∀ i, B₀ i ≠ 0 ∧ B₀' i ≠ 0)
    (h : Six.rk ((scales E B).comp Q - P.comp (scales E G)) ≤ r)
    (h' : Six.rk ((scales E B').comp Q - P'.comp (scales E G')) ≤ r)
    (h₀ : Six.rk ((scales E B₀).comp Q₀ - P.comp (scales E G₀)) ≤ r)
    (h₀' : Six.rk ((scales E B₀').comp Q₀ - P'.comp (scales E G₀')) ≤ r) :
    Six.rk ((scales E (B / B' * B₀' / B₀)).comp P -
      P.comp (scales E (G / G' * G₀' / G₀))) ≤ 4 * r := by
  have a := corner_pair (fun i => (hG i).2) (fun i => (hB i).2) h h'
  have b := corner_pair (fun i => (hG₀ i).2) (fun i => (hB₀ i).2) h₀ h₀'
  have g : ∀ i, (G₀ / G₀') i ≠ 0 := fun i => div_ne_zero (hG₀ i).1 (hG₀ i).2
  have d : ∀ i, (B₀ / B₀') i ≠ 0 := fun i => div_ne_zero (hB₀ i).1 (hB₀ i).2
  rw [← div_div_eq_mul_div, ← div_div_eq_mul_div, show 4 * r = r + r + (r + r) by omega]
  exact corner_pair g d a b

variable [DecidableEq ι] {I J : Finset ι}

/-- Each of the two opposite off-diagonal blocks costs at most the rank
of the original difference. -/
private theorem mask_rank_of_scales {X Y : ι → K}
    (hI : ∀ i, i ∈ I ↔ X i ≠ 0) (hJ : ∀ i, i ∈ J ↔ Y i ≠ 0)
    (h : Six.rk ((scales E Y).comp P - P.comp (scales E X)) ≤ r) :
    Six.rk ((mask E J).comp P - P.comp (mask E I)) ≤ r + r := by
  have hx := scales_support E hI
  have hy := scales_support E hJ
  have cx : (scales E X).comp (LinearMap.id - mask E I) = 0 := by
    rw [LinearMap.comp_sub, LinearMap.comp_id, ← hx.1, ← LinearMap.comp_assoc,
      scales_regular, sub_self]
  have cy : (LinearMap.id - mask E J).comp (scales E Y) = 0 := by
    rw [LinearMap.sub_comp, LinearMap.id_comp, ← hy.2, scales_regular, sub_self]
  let D := (scales E Y).comp P - P.comp (scales E X)
  have left : (scales E Y⁻¹).comp (D.comp (LinearMap.id - mask E I)) =
      (mask E J).comp P - (mask E J).comp (P.comp (mask E I)) := by
    unfold D
    rw [LinearMap.sub_comp, LinearMap.comp_assoc, LinearMap.comp_assoc, cx,
      LinearMap.comp_zero, sub_zero, ← LinearMap.comp_assoc, hy.1,
      LinearMap.comp_sub, LinearMap.comp_id, LinearMap.comp_sub]
  have right : ((LinearMap.id - mask E J).comp D).comp (scales E X⁻¹) =
      (mask E J).comp (P.comp (mask E I)) - P.comp (mask E I) := by
    unfold D
    rw [LinearMap.comp_sub, ← LinearMap.comp_assoc P, cy, LinearMap.zero_comp,
      LinearMap.sub_comp, LinearMap.zero_comp, LinearMap.comp_assoc, LinearMap.comp_assoc,
      hx.2, LinearMap.sub_comp, LinearMap.id_comp, zero_sub, neg_sub]
  rw [← sub_add_sub_cancel _ ((mask E J).comp (P.comp (mask E I))), ← left, ← right]
  exact (Six.rk_add _ _).trans (Nat.add_le_add
    ((Six.rk_comp_right _ _).trans ((Six.rk_comp_left _ _).trans h))
    ((Six.rk_comp_left _ _).trans ((Six.rk_comp_right _ _).trans h)))

/-- For two scalar comparisons, project onto the coordinates where the
respective scalar values differ. -/
theorem support_projector_rank {X X' Y Y' : ι → K}
    (hI : ∀ i, i ∈ I ↔ X i ≠ X' i) (hJ : ∀ i, i ∈ J ↔ Y i ≠ Y' i)
    (h : Six.rk ((scales E Y).comp P - P.comp (scales E X)) ≤ r)
    (h' : Six.rk ((scales E Y').comp P - P.comp (scales E X')) ≤ r) :
    Six.rk ((mask E J).comp P - P.comp (mask E I)) ≤ 4 * r := by
  have diff : Six.rk ((scales E (Y - Y')).comp P - P.comp (scales E (X - X'))) ≤ r + r := by
    rw [scales_sub, scales_sub, LinearMap.sub_comp, LinearMap.comp_sub, sub_sub_sub_comm]
    exact (Six.rk_sub _ _).trans (Nat.add_le_add h h')
  have hi : ∀ i, i ∈ I ↔ (X - X') i ≠ 0 := fun i => (hI i).trans sub_ne_zero.symm
  have hj : ∀ i, i ∈ J ↔ (Y - Y') i ≠ 0 := fun i => (hJ i).trans sub_ne_zero.symm
  exact (mask_rank_of_scales hi hj diff).trans_eq (by omega)

end PolylogExtractors.Amplify

end

/-! ## Duality induced by a nonzero binary functional on the field -/

section

namespace PolylogExtractors.Amplify.Chord

local notation "𝔽" => ZMod 2

/-- A symmetric biadditive form with zero radical identifies a binary space
with its dual. The first argument indexes the functional. -/
@[expose] def identify {U : Type} [AddCommGroup U] [Module 𝔽 U] [FiniteDimensional 𝔽 U]
    (P : U → U → 𝔽) (symm : ∀ x y, P x y = P y x)
    (add : ∀ x y z, P x (y + z) = P x y + P x z)
    (sep : ∀ x, (∀ y, P x y = 0) → x = 0) : U ≃ₗ[𝔽] Module.Dual 𝔽 U :=
  let row (x : U) : Module.Dual 𝔽 U := (AddMonoidHom.mk' (P x) (add x)).toZModLinearMap 2
  let f : U →ₗ[𝔽] Module.Dual 𝔽 U := (AddMonoidHom.mk' row (by
    intro x y
    apply LinearMap.ext
    intro z
    change P (x+y) z = P x z + P y z
    rw [symm (x+y), add, symm z x, symm z y])).toZModLinearMap 2
  LinearEquiv.ofInjectiveOfFinrankEq f (by
    refine (injective_iff_map_eq_zero f).mpr fun x hx => sep x fun y => ?_
    exact LinearMap.congr_fun hx y) (by simp)

variable {K ι : Type} [Field K] [Algebra 𝔽 K]

/-- Any nonzero field element can carry an arbitrary argument to the functional. -/
theorem separates {τ : K →ₗ[𝔽] 𝔽} (hτ : τ ≠ 0) {a : K} (h : ∀ z, τ (a*z) = 0) :
    a = 0 := by
  by_contra ha
  apply hτ
  apply LinearMap.ext
  intro z
  simpa only [mul_div_cancel₀ z ha, LinearMap.zero_apply] using h (z/a)

variable [Fintype K]

/-- All the functionals use one common τ with nonzero, site-dependent multipliers. -/
theorem multipliers (τ : K →ₗ[𝔽] 𝔽) (hτ : τ ≠ 0)
    (β : ι → K →ₗ[𝔽] 𝔽) (hβ : ∀ i, β i ≠ 0) :
    ∃ h : ι → K, (∀ i, h i ≠ 0) ∧ ∀ i a, β i a = τ (h i * a) := by
  let e : K ≃ₗ[𝔽] Module.Dual 𝔽 K :=
    identify (fun x y => τ (x*y)) (fun x y => congrArg τ (mul_comm x y))
      (fun x y z => by rw [mul_add, map_add]) (fun _ h => separates hτ h)
  refine ⟨fun i => e.symm (β i), ?_, ?_⟩
  · intro i hi
    exact hβ i ((e.apply_symm_apply (β i)).symm.trans ((congrArg e hi).trans (map_zero e)))
  intro i a
  exact (LinearMap.congr_fun (e.apply_symm_apply (β i)) a).symm

end PolylogExtractors.Amplify.Chord

end

/-! ## Nonzero row frequencies in field coordinates -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic

open Amplify.Chord
local notation "𝔽" => ZMod 2

variable {K J : Type} [Field K] [Algebra 𝔽 K] [Fintype K] [Fintype J]
    {d f : ℕ}

theorem sign_sum {I : Type} (s : Finset I) (z : I → 𝔽) :
    sign ((∑ i ∈ s, z i) = 0) = ∏ i ∈ s, sign (z i = 0) := by
  induction s using Finset.induction_on with
  | empty => simp [sign]
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, ← ih]
    exact (Bit.product _ _).symm

omit [Fintype K] in
private theorem nonzero_dual (enc : K ≃ₗ[𝔽] Word d) {z : Word d} (hz : z ≠ 0) :
    (Flat.linear z).comp enc.toLinearMap ≠ 0 := by
  intro h
  have zero : Flat.linear z = 0 := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨u, rfl⟩ := enc.surjective x
    exact LinearMap.congr_fun h u
  apply hz
  rw [← Flat.coords_linear z, zero]
  rfl

/-- Use a common nonzero functional and one scalar per active column. -/
theorem row_scalars (enc : K ≃ₗ[𝔽] Word d) {r : Row J d} (hr : r ≠ 0) :
    ∃ (τ : K →ₗ[𝔽] 𝔽) (c : J → K), τ ≠ 0 ∧ (∀ j ∈ active r, c j ≠ 0) ∧
      ∀ w : J → K, character r (fun j => enc (w j)) =
        ∏ j ∈ active r, sign (τ (c j * w j) = 0) := by
  obtain ⟨i, hi⟩ : ∃ i, r i ≠ 0 := by
    by_contra! h
    exact hr (funext h)
  let β (j : J) := (Flat.linear (r j)).comp enc.toLinearMap
  have hβ : β i ≠ 0 := nonzero_dual enc hi
  let pick (j : J) := if j ∈ active r then j else i
  have h (j : J) : β (pick j) ≠ 0 := by
    unfold pick
    split
    · next hj => exact nonzero_dual enc (mem_filter.mp hj).2
    · exact hβ
  obtain ⟨c, hc, eq⟩ := multipliers (β i) hβ (fun j => β (pick j)) h
  refine ⟨β i, c, hβ, fun j _ => hc j, fun w => ?_⟩
  unfold character
  refine Eq.trans (prod_subset (subset_univ (active r)) ?_).symm ?_
  · intro j _ hj
    have hz : r j = 0 := by simpa [active] using hj
    simp [hz, phase, sign]
  refine prod_congr rfl fun j hj => ?_
  rw [← eq, show pick j = j from ite_eq_left hj, Fourier.swap]
  rfl

/-- Pull a nonzero scalar multiple of the dual functional back
through the output window. -/
@[expose] def form (τ : K →ₗ[𝔽] 𝔽) (π : Word f →ₗ[𝔽] K) (z : K) :
    Word f →ₗ[𝔽] 𝔽 :=
  (AddMonoidHom.mk' (fun x => τ (z * π x)) (by
    intro x y
    rw [map_add, mul_add, map_add])).toZModLinearMap 2

omit [Fintype K] in
theorem form_ne {τ : K →ₗ[𝔽] 𝔽} {π : Word f →ₗ[𝔽] K} {z : K}
    (ht : τ ≠ 0) (hp : Function.Surjective π) (hz : z ≠ 0) :
    form τ π z ≠ 0 := by
  intro h
  refine hz (separates ht fun y => ?_)
  obtain ⟨x, rfl⟩ := hp y
  exact LinearMap.congr_fun h x

end PolylogExtractors.Mosaic

end

/-! ## Distance of the geometric row mask -/

section

namespace PolylogExtractors.Mosaic

open Classical Finset

variable {K : Type} [Field K] {J B : Type}

/-- The geometric mask with exponents from zero through `m - 1`. -/
@[expose] def entry (m : ℕ) (x y : K) : K :=
  ∑ i ∈ range m, (x * y) ^ i

/-- The first `s.card` moments determine the weights on the distinct labels in `s`. -/
private theorem moments_ne_zero (m : ℕ) (α : J → K) (ha : Function.Injective α)
    (s : Finset J) (hs : s.card ≤ m) (c : J → K) (hc : ∃ j ∈ s, c j ≠ 0) :
    (fun i : Fin m => ∑ j ∈ s, c j * α j ^ (i : ℕ)) ≠ 0 := by
  intro h
  let e := s.equivFin.symm
  have hinj : Function.Injective (fun j => α (e j).val) :=
    ha.comp (Subtype.val_injective.comp e.injective)
  have hz : (fun j => c (e j).val) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj
    intro i
    refine (e.sum_comp (fun j => c j.val * α j.val ^ (i : ℕ))).trans ?_
    refine (sum_coe_sort s (fun j => c j * α j ^ (i : ℕ))).trans ?_
    exact congrFun h (Fin.castLE hs i)
  obtain ⟨j, hj, hne⟩ := hc
  have hw := congrFun hz (e.symm ⟨j, hj⟩)
  simp only [Equiv.apply_symm_apply, Pi.zero_apply] at hw
  exact hne hw

/-- The weighted mask evaluates the polynomial whose coefficients are the moments. -/
private theorem eval_moments (m : ℕ) (α : J → K) (s : Finset J) (c : J → K) (y : K) :
    (∑ i : Fin m, (∑ j ∈ s, c j * α j ^ (i : ℕ)) * y ^ (i : ℕ)) =
      ∑ j ∈ s, c j * entry m (α j) y := by
  simp only [entry, ← Fin.sum_univ_eq_sum_range, sum_mul, mul_sum, mul_pow, mul_assoc]
  exact sum_comm

/-- A nonzero combination of at most `m` rows vanishes at fewer than `m` columns. -/
theorem distance [Fintype B] (m : ℕ) (α : J → K) (β : B → K)
    (ha : Function.Injective α) (hb : Function.Injective β)
    (s : Finset J) (hs : s.card ≤ m) (c : J → K) (hc : ∃ j ∈ s, c j ≠ 0) :
    Fintype.card B + 1 ≤
      (univ.filter (fun b : B => ∑ j ∈ s, c j * entry m (α j) (β b) ≠ 0)).card + m := by
  let value (b : B) := ∑ j ∈ s, c j * entry m (α j) (β b)
  have bound : (univ.filter fun b => value b = 0).card < m := by
    apply lt_of_not_ge
    intro h
    obtain ⟨t, ht, hcard⟩ := exists_subset_card_eq h
    let e := (Finset.equivFinOfCardEq hcard).symm
    have hinj : Function.Injective (fun b => β (e b).val) :=
      hb.comp (Subtype.val_injective.comp e.injective)
    apply moments_ne_zero m α ha s hs c hc
    apply Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero hinj
    intro b
    rw [eval_moments]
    exact (mem_filter.mp (ht (e b).property)).2
  have split := card_filter_add_card_filter_not (s := univ) (fun b => value b = 0)
  rw [card_univ, add_comm] at split
  rw [← split, add_assoc]
  exact Nat.add_le_add_left bound _

end PolylogExtractors.Mosaic

end
