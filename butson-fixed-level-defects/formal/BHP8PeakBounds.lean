module

public import BHP8PeakMean

public section

/- Bounds for the two principal components on 3n ≤ r ≤ 3(n+1). -/
noncomputable section
namespace BHP8.Peak

/-- Iterated average for two independent rotation coordinates. -/
@[expose] def duo (f : ℝ → ℝ → ℝ) : ℝ := rot fun s => rot (f s)

/-- Continuity conditions for averaging first in the second coordinate and then in the first. -/
structure Regular (f : ℝ → ℝ → ℝ) : Prop where
  /-- Each fixed first coordinate gives a continuous integrand in the second. -/
  inner (s : ℝ) : Continuous (f s)
  /-- The inner rotation average depends continuously on the first coordinate. -/
  outer : Continuous (fun s => rot (f s))

theorem separable {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Regular (fun s t => f s * g t) := by
  constructor
  · intro s
    exact continuous_const.mul hg
  · simp only [rot_scale]
    exact hf.mul continuous_const

theorem affine {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    {K : ℝ → ℝ → ℝ} (law : ∀ s t, K s t = a s + b t) (r : ℕ) :
    Regular (fun s t => K s t ^ r) := by
  have e : K = fun s t => a s + b t := funext fun s => funext (law s)
  rw [e]
  constructor
  · intro s
    fun_prop
  · exact continuous_inner ha hb r

theorem duo_mono {f g : ℝ → ℝ → ℝ} (hf : Regular f) (hg : Regular g)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, f s t ≤ g s t) :
    duo f ≤ duo g :=
  rot_mono hf.outer hg.outer fun s hs => rot_mono (hf.inner s) (hg.inner s) (h s hs)

theorem duo_product (f g : ℝ → ℝ) :
    duo (fun s t => f s * g t) = rot f * rot g := by
  unfold duo
  simp only [rot_scale]
  rw [mul_comm (rot f), ← rot_scale]
  apply congrArg rot
  funext s
  exact mul_comm _ _

theorem duo_const (c : ℝ) : duo (fun _ _ => c) = c := by
  simp only [duo, rot_const]

/-- Circle moment of the normalized trace in the identity sector. -/
@[expose] def first (r : ℕ) := avg fun s => cap s ^ r
/-- Joint rotation moment of the normalized trace in the identity sector. -/
@[expose] def joint (r : ℕ) := duo fun s t => pair s t ^ r

theorem first_bounds {n r : ℕ} (hn : 0 < n) (lo : 3*n ≤ r) (hi : r ≤ 3*(n+1)) :
    evenWt (n+1) ≤ first r ∧ first r ≤ evenWt n + 36 / (n : ℝ) := by
  have hc : Continuous (fun s => cap s ^ r) := by unfold cap; fun_prop
  have hb (m : ℕ) : Continuous (fun s => base s ^ m) := by unfold base; fun_prop
  constructor
  · rw [← avg_base]
    exact avg_mono (hb _) hc (fun _ h => one_lower hi h)
  · let d := 36 / (n : ℝ)
    calc
      _ ≤ avg (fun s => base s ^ n + d) :=
        avg_mono hc ((hb n).add continuous_const) (fun _ h => (upper hn lo h).1)
      _ = _ := by rw [avg_add (hb n) continuous_const, avg_base, avg_const]

theorem joint_bounds {n r : ℕ} (hn : 0 < n) (lo : 3*n ≤ r) (hi : r ≤ 3*(n+1)) :
    (rotWt (n+1))^2 ≤ joint r ∧ joint r ≤ (rotWt n + 216 / (n : ℝ)^2)^2 := by
  have hc (m : ℕ) : Continuous (fun s => cap s ^ m) := by unfold cap; fun_prop
  have hb (m : ℕ) : Continuous (fun s => base s ^ m) := by unfold base; fun_prop
  have hp : Regular (fun s t => pair s t ^ r) :=
    affine (a := fun s => 1-s/3) (b := fun t => -t/3)
      (by fun_prop) (by fun_prop) (K := pair) (by intros; unfold pair; ring) r
  constructor
  · have h := duo_mono (separable (hb (n+1)) (hb (n+1))) hp
      (fun _ hs _ ht => (two_slot hi hs ht).1)
    rw [duo_product, rot_base, ← pow_two] at h
    exact h
  · have h := duo_mono hp (separable (hc r) (hc r))
      (fun _ hs _ ht => (two_slot hi hs ht).2)
    rw [duo_product, ← pow_two] at h
    refine h.trans (pow_le_pow_left₀ ?_ ?_ 2)
    · rw [← rot_const 0]
      exact rot_mono continuous_const (hc r) (fun s hs =>
        pow_nonneg (by unfold cap; linarith [hs.2]) r)
    · let d := 216 / (n : ℝ)^2
      have c : Continuous (fun s => 2*s*base s ^ n) := by unfold base; fun_prop
      calc
        _ ≤ avg (fun s => 2*s*base s ^ n + d) :=
          avg_mono (f := fun s => 2*s*cap s ^ r) (by unfold cap; fun_prop)
            (c.add continuous_const) (fun _ h => (upper hn lo h).2)
        _ = _ := by
          rw [avg_add c continuous_const, avg_const]
          exact congrArg (fun x => x + d) (rot_base n)

end BHP8.Peak
end
