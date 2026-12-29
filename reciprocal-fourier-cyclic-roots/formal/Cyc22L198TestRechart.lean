module

public import Cyc22L198Chart

public section

namespace RF.CyclicRootRoles.At22.CompareAtlas
open scoped BigOperators Classical
noncomputable section
variable {A : Type} [CommRing A] [Algebra ℂ A]

private theorem l198_value_scale (a : A) (x : G → A) (j : Mark) :
    value (fun k => a * x k) j = a * value x j := by
  simp only [value, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem l198_gradient_scale (a : A) (d : Mark → A) (k : G) :
    gradient (fun j => a * d j) k = a * gradient d k := by
  simp only [gradient, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Generator readback on the original graph at a fixed weight and
original pair of pivots. The critical zero-time chart retains the
additional unit at the original primal pivot i. -/
theorem graph_test_rechart
    (w : Weight) (i : G) (m : Mark) (x : G → A) (c : Mark → A)
    (g a b : A) (iw : Mark → A)
    (ha : x 0 * a = 1) (hb : g * b = 1)
    (hw : ∀ j, algebraMap ℂ A (w j) * iw j = 1)
    (xi : x i = 1) (cm : c m = 1)
    (prod : ∀ j, value x j * c j = g * algebraMap ℂ A (w j))
    (row : ∀ k, gradient c k = 0) :
    let u : G → A := fun k => a * x k
    let v : Mark → A := fun j => x 0 * b * iw j * c j
    let g' : A := x 0 * value u m * iw m
    u 0 = 1 ∧ u i = a ∧
      (∀ j, value u j * v j = 1) ∧
      (∀ k, gradient (weightBy w v) k = 0) ∧
      g' = g ∧
      (∀ k, x 0 * u k = x k) ∧
      (∀ j, g' * algebraMap ℂ A (w j) * u i * v j = c j) := by
  let u : G → A := fun k => a * x k
  let v : Mark → A := fun j => x 0 * b * iw j * c j
  let g' := x 0 * value u m * iw m
  have ui : u i = a := by simp [u, xi]
  have gm : g' = g := by
    change x 0 * value (fun k => a * x k) m * iw m = g
    rw [l198_value_scale]
    have pm := prod m
    rw [cm, mul_one] at pm
    calc
      _ = (x 0 * a) * value x m * iw m := by ring
      _ = g := by rw [ha, one_mul, pm, mul_assoc, hw m, mul_one]
  refine ⟨by simpa [u, mul_comm] using ha, ui, ?_, ?_, gm, ?_, ?_⟩
  · intro j
    rw [show value u j = a * value x j from l198_value_scale a x j]
    change a * value x j * (x 0 * b * iw j * c j) = 1
    calc
      _ = (x 0 * a) * b * iw j * (value x j * c j) := by ring
      _ = (x 0 * a) * (g * b) * (algebraMap ℂ A (w j) * iw j) := by rw [prod j]; ring
      _ = _ := by rw [ha, hb, hw j, one_mul, one_mul]
  · intro k
    have read (j : Mark) : weightBy w v j = (x 0 * b) * c j := by
      change algebraMap ℂ A (w j) * (x 0 * b * iw j * c j) = _
      calc
        _ = (algebraMap ℂ A (w j) * iw j) * (x 0 * b * c j) := by ring
        _ = _ := by rw [hw j, one_mul]
    rw [funext read, l198_gradient_scale, row k, mul_zero]
  · intro k
    change x 0 * (a * x k) = x k
    rw [← mul_assoc, ha, one_mul]
  · intro j
    change g' * algebraMap ℂ A (w j) * u i * v j = c j
    rw [gm, ui]
    change g * algebraMap ℂ A (w j) * a * (x 0 * b * iw j * c j) = c j
    calc
      _ = (g * b) * (x 0 * a) * (algebraMap ℂ A (w j) * iw j) * c j := by ring
      _ = _ := by rw [hb, ha, hw j]; simp

/-- Reverse generator readback at the same mark and weight. The zeroth row
is recovered from the original balanced residue by CompareAtlas.complete. -/
theorem critical_test_rechart
    (w : Weight) (i : G) (m : Mark) (u : G → A) (v : Mark → A)
    (t : A) (iw : Mark → A)
    (bal : balanced w) (u0 : u 0 = 1) (ti : t * u i = 1)
    (hw : ∀ j, algebraMap ℂ A (w j) * iw j = 1)
    (inv : ∀ j, value u j * v j = 1)
    (partialRows : ∀ k, k ≠ 0 → gradient (weightBy w v) k = 0) :
    let x : G → A := fun k => t * u k
    let g : A := t * value u m * iw m
    let b : A := u i * v m * algebraMap ℂ A (w m)
    let c : Mark → A := fun j => g * algebraMap ℂ A (w j) * u i * v j
    x i = 1 ∧ c m = 1 ∧ g * b = 1 ∧
      (∀ j, value x j * c j = g * algebraMap ℂ A (w j)) ∧
      (∀ k, gradient c k = 0) ∧
      (∀ k, u i * x k = u k) ∧
      (∀ j, x 0 * b * iw j * c j = v j) := by
  let x : G → A := fun k => t * u k
  let g : A := t * value u m * iw m
  let b : A := u i * v m * algebraMap ℂ A (w m)
  let c : Mark → A := fun j => g * algebraMap ℂ A (w j) * u i * v j
  have gb : g * b = 1 := by
    change (t * value u m * iw m) * (u i * v m * algebraMap ℂ A (w m)) = 1
    calc
      _ = (t * u i) * (value u m * v m) * (algebraMap ℂ A (w m) * iw m) := by ring
      _ = _ := by rw [ti, inv m, hw m, one_mul, one_mul]
  have full := complete w bal u (weightBy w v) u0 (weighted_product w u v inv) partialRows
  refine ⟨ti, ?_, gb, ?_, ?_, ?_, ?_⟩
  · change g * algebraMap ℂ A (w m) * u i * v m = 1
    calc
      _ = g * b := by dsimp [b]; ring
      _ = _ := gb
  · intro j
    rw [show value x j = t * value u j from l198_value_scale t u j]
    change t * value u j * (g * algebraMap ℂ A (w j) * u i * v j) = _
    calc
      _ = (t * u i) * (value u j * v j) * (g * algebraMap ℂ A (w j)) := by ring
      _ = _ := by rw [ti, inv j, one_mul, one_mul]
  · intro k
    have read (j : Mark) : c j = (g * u i) * weightBy w v j := by
      dsimp [c, weightBy]
      ring
    change gradient c k = 0
    rw [funext read, l198_gradient_scale, full k, mul_zero]
  · intro k
    change u i * (t * u k) = u k
    rw [← mul_assoc, mul_comm (u i) t, ti, one_mul]
  · intro j
    change (t * u 0) * b * iw j * (g * algebraMap ℂ A (w j) * u i * v j) = v j
    rw [u0, mul_one]
    calc
      _ = (g * b) * (t * u i) * (algebraMap ℂ A (w j) * iw j) * v j := by ring
      _ = _ := by rw [gb, ti, hw j]; simp

end
end RF.CyclicRootRoles.At22.CompareAtlas
