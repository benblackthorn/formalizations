module

public import PSSeventhRadical

/-! Normalize the seventh-power derivative and identify radical directions. -/

public section
namespace PolynomialSums.Seventh

variable {K : Type} [Field K] [CharP K 2]

private theorem diff_scaled (w t : K) :
    (w * t + w) ^ 7 + (w * t) ^ 7 =
      w ^ 7 * ((t ^ 2 + t) ^ 3 + (t ^ 2 + t) + 1) := by
  grind only

/-- If the normalized derivative coordinate lies in the scaled subfield,
it annihilates the polar form. -/
theorem scaled_polar {n : ℕ} [Algebra F K]
    (e : V n ≃ₗ[F] K) (T : K →ₗ[F] F) (w s a : K) (hw : w ≠ 0)
    (hs : ∀ z, T z = T (s * z ^ 2)) (hc : s * w ^ 7 * a ^ 3 = 1)
    (L : V n →ₗ[F] K) (hL : ∀ x, L x = (e x / w) ^ 2 + e x / w) :
    ∃ B : V n →ₗ[F] V n →ₗ[F] F, (∀ u, B u u = 0) ∧
      (∀ u t, t ^ 4 = t → L u = a * t → ∀ x, B u x = 0) ∧
      ∀ u x, B u x =
        second (fun y => T ((e y) ^ 7)) (e.symm w) u x +
        second (fun y => T ((e y) ^ 7)) (e.symm w) u 0 := by
  let W := T.comp (LinearMap.mul F K (w ^ 7))
  let C := ((LinearMap.mul F K).compr₂ W).compl₁₂ (squaring.comp L) L
  let B := C + C.flip
  have hb (u x) : B u x = W ((L u) ^ 2 * L x + (L x) ^ 2 * L u) := by
    rw [map_add]
    rfl
  refine ⟨B, fun u => CharTwo.add_self_eq_zero (C u u), ?_, ?_⟩
  · intro u t ht hu x
    rw [hb, hu, map_add, CharTwo.add_eq_zero]
    change T (w ^ 7 * ((a * t) ^ 2 * L x)) = T (w ^ 7 * ((L x) ^ 2 * (a * t)))
    rw [hs]
    congr 1
    calc
      _ = w ^ 7 * (s * w ^ 7 * a ^ 3) * a * t ^ 4 * (L x) ^ 2 := by ring
      _ = _ := by rw [hc, ht]; ring
  · have hd (x : V n) : T ((e (x + e.symm w)) ^ 7) + T ((e x) ^ 7) =
        W ((L x) ^ 3 + L x + 1) := by
      have h := diff_scaled w (e x / w)
      rw [mul_div_cancel₀ _ hw] at h
      rw [← map_add, map_add e, e.apply_symm_apply, h, hL]
      rfl
    have he (u x : V n) : second (fun y => T ((e y) ^ 7)) (e.symm w) u x =
        W ((L (x + u)) ^ 3 + L (x + u) + 1) + W ((L x) ^ 3 + L x + 1) := by
      rw [← hd, ← hd]
      exact add_assoc _ _ _
    intro u x
    rw [hb, he, he]
    simp only [map_add L, map_zero L, ← map_add W]
    congr 1
    grind only

end PolynomialSums.Seventh
