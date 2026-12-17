module

public import PSSeventhData
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.ComputeDegree

/-! Polar forms and radicals of derivatives of the seventh power. -/

public section
noncomputable section
namespace PolynomialSums.Seventh

open Polynomial

variable {K : Type} [Field K]

section Forms

variable [Algebra F K] {T : K →ₗ[F] F}

theorem algebra_char_two : CharP K 2 := by
  apply CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero
  simpa only [map_ofNat, map_zero] using congrArg (algebraMap F K) (CharTwo.two_eq_zero (R := F))

/-- Squaring is linear over the binary field. -/
@[expose] def squaring [CharP K 2] : K →ₗ[F] K where
  toFun z := z ^ 2
  map_add' := CharTwo.add_sq
  map_smul' a z := by
    rcases (show ∀ a : F, a = 0 ∨ a = 1 by decide) a with rfl | rfl <;> simp

/-- The form takes a nonzero value on a scaled square since `x ↦ c * x²` permutes the field. -/
private theorem exists_nonzero_value [Finite K] [CharP K 2] (hT : T ≠ 0) {c : K} (hc : c ≠ 0) :
    ∃ x : K, T (c * x ^ 2) ≠ 0 := by
  have surj : Function.Surjective fun x : K => c * x ^ 2 :=
    Finite.surjective_of_injective fun _ _ h => CharTwo.sq_injective (mul_left_cancel₀ hc h)
  obtain ⟨z, hz⟩ := not_forall.mp (mt LinearMap.ext hT)
  obtain ⟨x, rfl⟩ := surj z
  exact ⟨x, hz⟩

/-- The forms `z ↦ T (c * z²)` exhaust the dual, so one of them equals `T`. -/
theorem square_multiplier [Finite K] [CharP K 2] (hT : T ≠ 0) :
    ∃ s : K, s ≠ 0 ∧ ∀ z : K, T z = T (s * z ^ 2) := by
  let M : K →ₗ[F] K →ₗ[F] F := ((LinearMap.mul F K).compr₂ T).compl₂ squaring
  have hinj : Function.Injective M := by
    refine (injective_iff_map_eq_zero M).mpr fun c hc => ?_
    by_contra h
    obtain ⟨x, hx⟩ := exists_nonzero_value hT h
    exact hx (LinearMap.congr_fun hc x)
  have : FiniteDimensional F K := Module.Finite.of_finite
  have hsurj : Function.Surjective M :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Module.finrank_linearMap_self F F K).symm).mp hinj
  obtain ⟨s, hs⟩ := hsurj T
  refine ⟨s, ?_, fun z => LinearMap.congr_fun hs.symm z⟩
  rintro rfl
  exact hT (hs.symm.trans (map_zero M))

/-- Apply the square identity twice to the last term to get a common fourth power. -/
private theorem collect_fourth_powers {s : K} (hs : ∀ z : K, T z = T (s * z ^ 2))
    (A B E v : K) :
    T (A * v ^ 4 + B * v ^ 2 + E * v) =
      T ((A + s * B ^ 2 + s ^ 3 * E ^ 4) * v ^ 4) := by
  rw [map_add, map_add, hs (B * v ^ 2), hs (E * v), hs (s * (E * v) ^ 2),
    ← map_add, ← map_add]
  congr 1
  ring

end Forms

/-- In characteristic two only the six mixed terms survive the third difference. -/
private theorem seventh_polar [CharP K 2] (x w u v : K) :
    ((x + v + u + w) ^ 7 + (x + v + u) ^ 7 + (x + v + w) ^ 7 + (x + v) ^ 7) +
      ((x + u + w) ^ 7 + (x + u) ^ 7 + (x + w) ^ 7 + x ^ 7) =
      (w * u ^ 2 + w ^ 2 * u) * v ^ 4 + (w * u ^ 4 + w ^ 4 * u) * v ^ 2 +
        (w ^ 2 * u ^ 4 + w ^ 4 * u ^ 2) * v := by
  grind only

/-- Coefficient of the fourth power of the translation, as a polynomial in `u`. -/
private def radicalPoly (w s : K) : K[X] :=
  (C w * X ^ 2 + C (w ^ 2) * X) + C s * (C w * X ^ 4 + C (w ^ 4) * X) ^ 2 +
    C (s ^ 3) * (C (w ^ 2) * X ^ 4 + C (w ^ 4) * X ^ 2) ^ 4

private theorem radicalPoly_degree {w s : K} (hw : w ≠ 0) (hs : s ≠ 0) :
    (radicalPoly w s).natDegree = 16 := by
  -- The only term of degree sixteen has coefficient s³ w⁸.
  unfold radicalPoly
  compute_degree!

/-- The change under translation is independent of the base point. -/
private theorem second_shift {n : ℕ} [Algebra F K] [CharP K 2] (e : V n ≃ₗ[F] K)
    {T : K →ₗ[F] F} {s : K} (hs : ∀ z : K, T z = T (s * z ^ 2)) (w u x v : V n) :
    second (fun y => T ((e y) ^ 7)) w u (x + v) + second (fun y => T ((e y) ^ 7)) w u x =
      T ((radicalPoly (e w) s).eval (e u) * (e v) ^ 4) := by
  simp only [second, map_add e, ← map_add T]
  rw [seventh_polar, collect_fourth_powers hs]
  simp only [radicalPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X]

/-- Exactly the roots give constant second differences. Every other direction admits a flip. -/
theorem seventh_radical {n : ℕ} {K : Type} [Field K] [Algebra F K]
    (e : V n ≃ₗ[F] K) (T : K →ₗ[F] F) (hT : T ≠ 0) :
    SmallRadical (fun x => T ((e x) ^ 7)) := by
  classical
  have : Finite K := Finite.of_surjective e e.surjective
  have : CharP K 2 := algebra_char_two
  obtain ⟨s, hs, hsq⟩ := square_multiplier hT
  intro w hw
  let p := radicalPoly (e w) s
  have hd : p.natDegree = 16 := radicalPoly_degree (e.map_ne_zero_iff.mpr hw) hs
  have hp : p ≠ 0 := ne_zero_of_natDegree_gt (show 0 < p.natDegree by rw [hd]; decide)
  let B := p.roots.toFinset.map e.symm.toEquiv.toEmbedding
  have mem (u : V n) : u ∈ B ↔ p.eval (e u) = 0 := by
    unfold B
    rw [Finset.mem_map_equiv, Multiset.mem_toFinset, mem_roots hp]
    rfl
  refine ⟨B, ?_, ?_, ?_⟩
  · unfold B
    rw [Finset.card_map]
    exact p.roots.toFinset_card_le.trans ((card_roots' p).trans hd.le)
  · intro u hu x
    rw [← CharTwo.add_eq_zero]
    have h := second_shift e hsq w u 0 x
    rw [zero_add, (mem u).mp hu, zero_mul, map_zero] at h
    exact h
  intro u hu
  obtain ⟨z, hz⟩ := exists_nonzero_value hT (mt (mem u).mpr hu)
  obtain ⟨v, rfl⟩ := Finite.surjective_of_injective (CharTwo.sq_injective (R := K)) z
  rw [← pow_mul] at hz
  refine ⟨e.symm v, fun x => ?_⟩
  rw [Ne, ← CharTwo.add_eq_zero, second_shift e hsq, e.apply_symm_apply]
  exact hz

/-- For a square-invariant form and direction one, the two intermediate powers cancel. -/
private theorem radicalPoly_one [CharP K 2] (z : K) :
    (radicalPoly 1 1).eval z = z ^ 16 + z := by
  simp only [radicalPoly, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  grind only

/-- The alternating polar form in direction one vanishes on the fixed points of `z ↦ z¹⁶`. -/
theorem trace_polar {n : ℕ} {K : Type} [Field K] [Algebra F K]
    (e : V n ≃ₗ[F] K) (T : K →ₗ[F] F) (hs : ∀ z : K, T (z ^ 2) = T z) :
    ∃ B : V n →ₗ[F] V n →ₗ[F] F, (∀ u, B u u = 0) ∧
      (∀ u, (e u) ^ 16 = e u → ∀ x, B u x = 0) ∧
      ∀ u x, B u x =
        second (fun y => T ((e y) ^ 7)) (e.symm 1) u x +
        second (fun y => T ((e y) ^ 7)) (e.symm 1) u 0 := by
  have : CharP K 2 := algebra_char_two
  let fourth : K →ₗ[F] K := squaring.comp squaring
  have hfourth (z : K) : fourth z = z ^ 4 := (pow_mul z 2 2).symm
  let B := ((LinearMap.mul F K).compr₂ T).compl₁₂
    ((fourth.comp fourth + LinearMap.id).comp e.toLinearMap) (fourth.comp e.toLinearMap)
  have hB (u x : V n) : B u x = T (((e u) ^ 16 + e u) * (e x) ^ 4) := by
    change T ((fourth (fourth (e u)) + e u) * fourth (e x)) = _
    simp only [hfourth, ← pow_mul]
  have hsq (z : K) : T z = T (1 * z ^ 2) := by rw [one_mul, hs]
  have polar (u x : V n) : B u x =
      second (fun y => T ((e y) ^ 7)) (e.symm 1) u x +
      second (fun y => T ((e y) ^ 7)) (e.symm 1) u 0 := by
    have h := second_shift e hsq (e.symm 1) u 0 x
    rw [zero_add, e.apply_symm_apply, radicalPoly_one] at h
    exact (hB u x).trans h.symm
  refine ⟨B, ?_, ?_, polar⟩
  · intro u
    rw [polar, CharTwo.add_eq_zero]
    simp only [second, map_add e, map_zero e, CharTwo.add_self_eq_zero, zero_add]
    ac_rfl
  · intro u hu x
    rw [hB, hu, CharTwo.add_self_eq_zero, zero_mul, map_zero]

end PolynomialSums.Seventh
