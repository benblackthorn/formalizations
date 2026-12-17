module

public import PSSeventhRadical
import PSSeventhField
import PSSeventhFixed
import PSSeventhParity
import PSSeventhScaled
import PSSeventhSpace

/-! In dimension at least seven, each nonzero component of the seventh power admits
a direction with a large radical. -/

public section
open Module
namespace PolynomialSums.Seventh

variable {n : ℕ} {K : Type} [Field K] [Algebra F K]

/-- The inverse image of a subspace in the range adds the kernel dimension. -/
private theorem dim_lift (L : V n →ₗ[F] K) (E : Submodule F K) (hle : E ≤ LinearMap.range L) :
    finrank F (E.comap L) = finrank F E + finrank F (LinearMap.ker L) := by
  have hker : LinearMap.ker L ≤ E.comap L := fun x hx => by
    rw [Submodule.mem_comap, LinearMap.mem_ker.mp hx]
    exact E.zero_mem
  have h := (L.domRestrict (E.comap L)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, Submodule.map_comap_eq_of_le hle,
    LinearMap.ker_domRestrict, (Submodule.comapSubtypeEquivOfLe hker).finrank_eq] at h
  exact h.symm

/-- Change from coordinates `x` to `e x / w` before applying the Artin–Schreier map. -/
private theorem rescale [Finite K] (e : V n ≃ₗ[F] K) {w : K} (hw : w ≠ 0)
    (A : K →ₗ[F] K) :
    ∃ L : V n →ₗ[F] K, (∀ x, L x = A (e x / w)) ∧ LinearMap.range L = LinearMap.range A ∧
      finrank F (LinearMap.ker L) = finrank F (LinearMap.ker A) := by
  let E := e.trans ((LinearEquiv.smulOfNeZero K K w⁻¹ (inv_ne_zero hw)).restrictScalars F)
  let L := A.comp E.toLinearMap
  have hr : LinearMap.range L = LinearMap.range A :=
    LinearMap.range_comp_of_range_eq_top A (LinearMap.range_eq_top.mpr E.surjective)
  refine ⟨L, fun x => ?_, hr, ?_⟩
  · change A (w⁻¹ * e x) = _
    rw [div_eq_mul_inv, mul_comm]
  · have h := L.finrank_range_add_finrank_ker
    rw [hr, e.finrank_eq, ← A.finrank_range_add_finrank_ker] at h
    exact Nat.add_left_cancel h

/-- A single nonzero value of `v` satisfies all trace constraints on a space of dimension
one or two. In the one-dimensional case repeat the first equation. -/
private theorem choose_scale [Finite K] (e : V n ≃ₗ[F] K) (hn : 7 ≤ n) (s : K)
    (P : K →ₗ[F] F) (D : Submodule F K)
    (hd : finrank F D = if 2 ∣ n then 2 else 1) :
    ∃ v : K, v ≠ 0 ∧ ∀ t ∈ D, P (s ^ 2 * v ^ 7 * t) = 0 := by
  let g := if 2 ∣ n then 2 else 1
  have hg : 1 ≤ g ∧ g ≤ 2 := by unfold g; split <;> omega
  let b : Basis (Fin g) F D := finBasisOfFinrankEq F D hd
  let i : Fin g := ⟨0, by omega⟩
  let j : Fin g := ⟨g - 1, by omega⟩
  let Q := fun k : Fin g => P.comp (LinearMap.mul F K (s ^ 2 * (b k : K)))
  obtain ⟨v, hv, hi, hj⟩ := common_zero e hn (Q i) (Q j)
  let W := (P.comp (LinearMap.mul F K (s ^ 2 * v ^ 7))).domRestrict D
  have hz : W = 0 := by
    refine b.ext fun k => ?_
    suffices h : Q k (v ^ 7) = 0 by
      change P (s ^ 2 * (b k : K) * v ^ 7) = 0 at h
      change P (s ^ 2 * v ^ 7 * (b k : K)) = 0
      rwa [mul_right_comm]
    have both : k = i ∨ k = j := by
      simp only [Fin.ext_iff, i, j]
      omega
    rcases both with rfl | rfl
    · exact hi
    · exact hj
  exact ⟨v, hv, fun t ht => LinearMap.congr_fun hz ⟨t, ht⟩⟩

/-- Pull the scaled subfield back under the normalized derivative coordinate. -/
private theorem scaled_space [CharP K 2] (e : V n ≃ₗ[F] K) {a w : K} (ha : a ≠ 0) (hw : w ≠ 0)
    (D : Submodule F K) (L : V n →ₗ[F] K) (hker : finrank F (LinearMap.ker L) = 1)
    (hL : ∀ x, L x = (e x / w) ^ 2 + e x / w)
    (him : ∀ t ∈ D, a * t ∈ LinearMap.range L) :
    ∃ R : Submodule F (V n), finrank F R = finrank F D + 1 ∧ e.symm w ∈ R ∧
      ∀ u ∈ R, ∃ t ∈ D, L u = a * t := by
  let M := (LinearMap.mul F K a).domRestrict D
  have inj : Function.Injective M := fun _ _ h => Subtype.ext (mul_left_cancel₀ ha h)
  have hle : LinearMap.range M ≤ LinearMap.range L := by
    rintro _ ⟨t, rfl⟩
    exact him _ t.property
  refine ⟨(LinearMap.range M).comap L, ?_, ?_, ?_⟩
  · rw [dim_lift L _ hle, LinearMap.finrank_range_of_inj inj, hker]
  · rw [Submodule.mem_comap, hL, e.apply_symm_apply, div_self hw, one_pow,
      CharTwo.add_self_eq_zero]
    exact Submodule.zero_mem _
  · rintro _ ⟨t, ht⟩
    exact ⟨t, t.property, ht.symm⟩

omit [Algebra F K] in
/-- A normalization that makes every scaled fourth-power fixed point radical. -/
private theorem normalize_scale {s v : K} (hs : s ≠ 0) (hv : v ≠ 0) :
    ∃ w : K, w ≠ 0 ∧ s * w ^ 7 * (s ^ 2 * v ^ 7) ^ 3 = 1 := by
  have h := mul_ne_zero hs (pow_ne_zero 3 hv)
  refine ⟨(s * v ^ 3)⁻¹, inv_ne_zero h, ?_⟩
  rw [inv_pow, mul_comm s, mul_assoc,
    show s * (s ^ 2 * v ^ 7) ^ 3 = (s * v ^ 3) ^ 7 by ring,
    inv_mul_cancel₀ (pow_ne_zero 7 h)]

/-- An isotropic space containing the direction makes the first difference affine. -/
theorem affine_section {r l : ℕ} (hl : 2 * l ≤ n + r + 1) (hrl : r ≤ l)
    (f : V n → F) (w : V n) (R : Submodule F (V n)) (hR : finrank F R = r)
    (hw : w ∈ R) (B : V n →ₗ[F] V n →ₗ[F] F) (ha : ∀ x, B x x = 0)
    (hz : ∀ u ∈ R, ∀ x, B u x = 0)
    (hp : ∀ u x, B u x = second f w u x + second f w u 0) :
    ∃ U : Submodule F (V n), finrank F U = l ∧ w ∈ U ∧
      ∀ u ∈ U, ∀ x ∈ U, second f w u x = second f w u 0 := by
  obtain ⟨U, hRU, hU, hB⟩ := isotropic hl hrl B ha R hR hz
  refine ⟨U, hU, hRU hw, fun u hu x hx => ?_⟩
  rw [← CharTwo.add_eq_zero, ← hp]
  exact hB u hu x hx

/-- Every nonzero component admits an affine derivative on a space of dimension
`n / 2 + 2` containing its direction. The small subfield contributes one or two
dimensions, and the Artin–Schreier kernel contributes one more. -/
theorem component_section {l : ℕ} (hn : 7 ≤ n) (hl : l = n / 2 + 2)
    (e : V n ≃ₗ[F] K) {T : K →ₗ[F] F} (hT : T ≠ 0) :
    ∃ (w : V n) (U : Submodule F (V n)), w ≠ 0 ∧ finrank F U = l ∧ w ∈ U ∧
      ∀ u ∈ U, ∀ x ∈ U, second (fun y => T ((e y) ^ 7)) w u x =
        second (fun y => T ((e y) ^ 7)) w u 0 := by
  have : Finite K := Finite.of_equiv (V n) e.toEquiv
  have : CharP K 2 := algebra_char_two
  obtain ⟨s, hs, hsq⟩ := square_multiplier hT
  obtain ⟨A, P, hA, hk, hi⟩ := as_image (K := K)
  obtain ⟨D, hD, h4⟩ := small_field e
  obtain ⟨v, hv, hz⟩ := choose_scale e hn s P D hD
  let a := s ^ 2 * v ^ 7
  have ha : a ≠ 0 := mul_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ hv)
  obtain ⟨w, hw, hc⟩ := normalize_scale hs hv
  obtain ⟨L, hL, him, hker⟩ := rescale e hw A
  have hp (x) : L x = (e x / w) ^ 2 + e x / w := (hL x).trans (hA _)
  have hsub (t) (ht : t ∈ D) : a * t ∈ LinearMap.range L := by
    rw [him, hi]
    exact LinearMap.mem_ker.mpr (hz t ht)
  obtain ⟨R, hR, hwR, ht⟩ := scaled_space e ha hw D L (hker.trans hk) hp hsub
  obtain ⟨B, hB, hzero, polar⟩ := scaled_polar e T w s a hw hsq hc L hp
  have rad (u) (hu : u ∈ R) : ∀ x, B u x = 0 := by
    obtain ⟨t, htd, he⟩ := ht u hu
    exact hzero u t (h4 _ htd) he
  have dim : 2 * l ≤ n + (finrank F D + 1) + 1 ∧ finrank F D + 1 ≤ l := by
    rw [hD]
    split <;> omega
  obtain ⟨U, hU, hmem, hsec⟩ :=
    affine_section dim.1 dim.2 _ _ R hR hwR B hB rad polar
  exact ⟨e.symm w, U, e.symm.map_ne_zero_iff.mpr hw, hU, hmem, hsec⟩

end PolynomialSums.Seventh
