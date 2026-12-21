module

public import PEJointCellsTarget

public section
noncomputable section

/-! # Centered Poisson moments through order four -/

section

open Classical

namespace PolylogExtractors.Quartic

private def mixed (x : ℕ) (z : ℝ) (p : Prop) (j m : ℕ) : ℝ :=
  if p then z ^ m * ((x.descFactorial j : ℝ) - z ^ j) else 0

-- The recurrence also holds below the cutoff, where the factorial vanishes.
private theorem cast_succ (x j : ℕ) :
    (x.descFactorial (j + 1) : ℝ) = (x.descFactorial j : ℝ) * ((x : ℝ) - j) := by
  rw [mul_sub, eq_sub_iff_add_eq, mul_comm _ (j : ℝ)]
  exact_mod_cast (Nat.descFactorial_mul_self x j).symm

private theorem centered_one (x : ℕ) (z : ℝ) (p : Prop) :
    (if p then ((x : ℝ) - z) ^ 1 - 0 else 0) = mixed x z p 1 0 := by
  simp [mixed]

private theorem centered_two (x : ℕ) (z : ℝ) (p : Prop) :
    (if p then ((x : ℝ) - z) ^ 2 - z else 0) =
      mixed x z p 2 0 + mixed x z p 1 0 - 2 * mixed x z p 1 1 := by
  unfold mixed
  split
  · rw [cast_succ x 1, Nat.descFactorial_one, Nat.cast_one]
    ring
  · ring

private theorem centered_three (x : ℕ) (z : ℝ) (p : Prop) :
    (if p then ((x : ℝ) - z) ^ 3 - z else 0) =
      mixed x z p 3 0 + 3 * mixed x z p 2 0 + mixed x z p 1 0 -
        3 * mixed x z p 2 1 - 3 * mixed x z p 1 1 + 3 * mixed x z p 1 2 := by
  unfold mixed
  split
  · rw [cast_succ x 2, cast_succ x 1, Nat.descFactorial_one, Nat.cast_one, Nat.cast_ofNat]
    ring
  · ring

private theorem centered_four (x : ℕ) (z : ℝ) (p : Prop) :
    (if p then ((x : ℝ) - z) ^ 4 - (3 * z ^ 2 + z) else 0) =
      mixed x z p 4 0 + 6 * mixed x z p 3 0 + 7 * mixed x z p 2 0 + mixed x z p 1 0 -
        4 * mixed x z p 3 1 - 12 * mixed x z p 2 1 - 4 * mixed x z p 1 1 +
        6 * mixed x z p 2 2 + 6 * mixed x z p 1 2 - 4 * mixed x z p 1 3 := by
  unfold mixed
  split
  · rw [cast_succ x 3, cast_succ x 2, cast_succ x 1, Nat.descFactorial_one]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    ring
  · ring

/-- Normalized mixed factorial errors control the first four centered moment errors.
The averages retain the original denominator even when some cells are discarded. -/
theorem poisson_moments {α : Type} [Fintype α] [Nonempty α]
    (x : α → ℕ) (z : α → ℝ) (keep : α → Prop) {Z τ : ℝ}
    (hZ : 1 ≤ Z) (hz : ∀ c, 0 ≤ z c ∧ z c ≤ Z) (hτ : 0 ≤ τ)
    (h : ∀ j m : ℕ, 1 ≤ j → j ≤ 4 → m ≤ 4 - j →
      |avg (fun c => if keep c then
        z c ^ m / Z ^ m * (((x c).descFactorial j : ℝ) - z c ^ j) else 0)| ≤ τ) :
    |avg (fun c => if keep c then ((x c : ℝ) - z c) ^ 1 - 0 else 0)| ≤ 256 * Z ^ 4 * τ ∧
    |avg (fun c => if keep c then ((x c : ℝ) - z c) ^ 2 - z c else 0)| ≤ 256 * Z ^ 4 * τ ∧
    |avg (fun c => if keep c then ((x c : ℝ) - z c) ^ 3 - z c else 0)| ≤ 256 * Z ^ 4 * τ ∧
    |avg (fun c => if keep c then ((x c : ℝ) - z c) ^ 4 - (3 * z c ^ 2 + z c) else 0)| ≤
      256 * Z ^ 4 * τ := by
  obtain ⟨c⟩ := ‹Nonempty α›
  have hZ₀ := (hz c).1.trans (hz c).2
  have hb : 0 ≤ Z ^ 4 * τ := mul_nonneg (pow_nonneg hZ₀ _) hτ
  have bound (j m : ℕ) (hj : 1 ≤ j) (hjm : j + m ≤ 4) :
      |avg (fun c => mixed (x c) (z c) (keep c) j m)| ≤ Z ^ 4 * τ := by
    have hm : 0 < Z ^ m := zero_lt_one.trans_le (one_le_pow₀ hZ)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hZ
      (show m ≤ 4 by omega)) hτ)
    rw [mul_comm (Z ^ m), ← div_le_iff₀ hm, ← abs_of_nonneg hm.le, ← abs_div, ← Avg.div]
    simpa only [mixed, ite_div, zero_div, div_mul_eq_mul_div] using
      h j m hj (by omega) (by omega)
  have h10 := abs_le.mp (bound 1 0 (by decide) (by decide))
  have h11 := abs_le.mp (bound 1 1 (by decide) (by decide))
  have h12 := abs_le.mp (bound 1 2 (by decide) (by decide))
  have h13 := abs_le.mp (bound 1 3 (by decide) (by decide))
  have h20 := abs_le.mp (bound 2 0 (by decide) (by decide))
  have h21 := abs_le.mp (bound 2 1 (by decide) (by decide))
  have h22 := abs_le.mp (bound 2 2 (by decide) (by decide))
  have h30 := abs_le.mp (bound 3 0 (by decide) (by decide))
  have h31 := abs_le.mp (bound 3 1 (by decide) (by decide))
  have h40 := abs_le.mp (bound 4 0 (by decide) (by decide))
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [centered_one, abs_le]
    constructor <;> linarith only [hb, h10]
  · simp only [centered_two, Avg.add, Avg.sub, Avg.cmul, abs_le]
    constructor <;> linarith only [hb, h10, h11, h20]
  · simp only [centered_three, Avg.add, Avg.sub, Avg.cmul, abs_le]
    constructor <;> linarith only [hb, h10, h11, h12, h20, h21, h30]
  · simp only [centered_four, Avg.add, Avg.sub, Avg.cmul, abs_le]
    constructor <;> linarith only [hb, h10, h11, h12, h13, h20, h21, h22, h30, h31, h40]

end PolylogExtractors.Quartic

end

/-! ## A quartic bound for the mean deficit -/

section

open Classical

namespace PolylogExtractors.Quartic

/-- With `a = t/s`, the two branches of the positive part leave sums of squares. -/
theorem pos_le (x z s a : ℝ) (hs : 0 ≤ s) :
    4*s*pos (z-x) ≤ s^2 - (2*s - 2*a*s^2)*(x-z) + (1 + 2*a^2*s^2)*(x-z)^2
      - 2*a*(x-z)^3 + 2*a^2*(x-z)^4 := by
  rw [pos, ← neg_sub x z, mul_max_of_nonneg _ _ (by positivity), mul_zero]
  generalize x-z = y
  apply max_le
  · linarith only [sq_nonneg (y+s - a*y*(y-s)), sq_nonneg (a*y*(y+s))]
  · linarith only [sq_nonneg (y-s - a*y*(y+s)), sq_nonneg (a*y*(y-s))]

-- On kept cells the cubic term saves at least a*z after the moment substitutions.
-- On discarded cells the deficit costs at most B.
private theorem cell_le (k : Prop) {x z s a B : ℝ} (hs : 0 ≤ s)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (hzB : z ≤ B) (ha : 0 ≤ a)
    (ha₁ : a ≤ 1/64) (ha₂ : a*s^2 ≤ 1/64) (haz : a*z ≤ 1/64) :
    4*s*pos (z-x) ≤ s^2 + (1-a)*z
      - (2*s - 2*a*s^2)*(if k then x-z else 0)
      + (1 + 2*a^2*s^2)*(if k then (x-z)^2-z else 0)
      - 2*a*(if k then (x-z)^3-z else 0)
      + 2*a^2*(if k then (x-z)^4-(3*z^2+z) else 0)
      + 4*s*B*(if k then 0 else 1) := by
  by_cases hk : k
  · simp [hk]
    have h : 2*a*s^2 + 2*a*(3*z+1) ≤ 1 := by linarith only [ha₁, ha₂, haz]
    apply (pos_le x z s a hs).trans
    linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg ha hz)]
  · simp [hk]
    have h : pos (z-x) ≤ B := (max_le (sub_le_self z hx) hz).trans hzB
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 4*s)).trans
      (le_add_of_nonneg_left (add_nonneg (sq_nonneg s)
        (mul_nonneg (by linarith only [ha₁]) hz)))

-- Each moment coefficient has absolute value at most 2*s.
private theorem errors_le {s a B θ e₁ e₂ e₃ e₄ b : ℝ}
    (hs : 1 ≤ s) (hB : 1 ≤ B) (ha : 0 ≤ a) (ha₁ : a ≤ 1/64) (ha₂ : a*s^2 ≤ 1/64)
    (h₁ : |e₁| ≤ θ) (h₂ : |e₂| ≤ θ) (h₃ : |e₃| ≤ θ) (h₄ : |e₄| ≤ θ)
    (hb : b ≤ 16*θ) (hcover : 72*s*B*θ ≤ a*s^2) :
    s^2 + (1-a)*s^2 - (2*s - 2*a*s^2)*e₁ + (1 + 2*a^2*s^2)*e₂
      - 2*a*e₃ + 2*a^2*e₄ + 4*s*B*b ≤ 4*s*(s/2) := by
  have hθ := (abs_nonneg _).trans h₁
  have bound {c e : ℝ} (hc : 0 ≤ c) (hcs : c ≤ 2*s) (he : e ≤ θ) :
      c*e ≤ 2*s*θ :=
    (mul_le_mul_of_nonneg_left he hc).trans (mul_le_mul_of_nonneg_right hcs hθ)
  have m₁ := bound (c := 2*s - 2*a*s^2) (by linarith only [hs, ha₂])
    (sub_le_self _ (by positivity)) ((neg_le_abs _).trans h₁)
  have m₂ := bound (c := 1 + 2*a^2*s^2) (by positivity)
    (by linarith only [hs, ha₁, mul_le_mul_of_nonneg_left ha₂ ha]) ((le_abs_self _).trans h₂)
  have m₃ := bound (c := 2*a) (by positivity) (by linarith only [hs, ha₁])
    ((neg_le_abs _).trans h₃)
  have m₄ := bound (c := 2*a^2) (by positivity)
    (by linarith only [hs, ha₁, mul_le_mul_of_nonneg_left ha₁ ha]) ((le_abs_self _).trans h₄)
  have mb := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 4*s*B)
  have h := mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ s*θ)
  linarith only [m₁, m₂, m₃, m₄, mb, h, hcover]

/-- The four centered moment errors are averaged over the full space, with zero
    contribution from discarded cells. The transfer uses `θ = 256*M^4 / (2:ℝ)^L`. -/
theorem avg_pos_le {α : Type} [Fintype α] [Nonempty α]
    {z x : α → ℝ} {keep : α → Prop} {J s θ : ℝ}
    (hJ : 1 ≤ J) (hs : 1 ≤ s) (hmean : avg z = s^2)
    (hz : ∀ i, 0 ≤ z i) (hcap : ∀ i, z i ≤ J*s^2) (hx : ∀ i, 0 ≤ x i)
    (hbad : (avg fun i => if keep i then 0 else 1) ≤ 16*θ)
    (hprec : 2^20*J^2*s^4*θ ≤ 1)
    (h₁ : |avg (fun i => if keep i then x i - z i else 0)| ≤ θ)
    (h₂ : |avg (fun i => if keep i then (x i - z i)^2 - z i else 0)| ≤ θ)
    (h₃ : |avg (fun i => if keep i then (x i - z i)^3 - z i else 0)| ≤ θ)
    (h₄ : |avg (fun i => if keep i then (x i - z i)^4 - (3*(z i)^2 + z i) else 0)| ≤ θ) :
    (avg fun i => pos (z i - x i)) ≤ s/2 := by
  let a := 1/(64*J*s^2)
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have ha : 0 ≤ a := by unfold a; positivity
  have hscale : 64*J*(a*s^2) = 1 := by unfold a; field_simp
  have haB : a*(J*s^2) = 1/64 := by linarith only [hscale]
  have hB : 1 ≤ J*s^2 := one_le_mul_of_one_le_of_one_le hJ (one_le_pow₀ hs)
  have ha₁ := (le_mul_of_one_le_right ha hB).trans_eq haB
  have ha₂ := (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg s) hJ) ha).trans_eq haB
  have hcover : 72*s*(J*s^2)*θ ≤ a*s^2 := by
    have hθ := (abs_nonneg _).trans h₁
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 64*J)
    rw [hscale]
    calc
      _ = 4608*J^2*s^3*θ := by ring
      _ ≤ 2^20*J^2*s^4*θ := by gcongr <;> norm_num
      _ ≤ 1 := hprec
  have h := Avg.mono fun i => cell_le (keep i) hs0.le (hx i) (hz i) (hcap i) ha ha₁ ha₂
    ((mul_le_mul_of_nonneg_left (hcap i) ha).trans_eq haB)
  simp only [Avg.add, Avg.sub, Avg.cmul, Avg.const, hmean] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*s)
  exact h.trans (errors_le hs hB ha ha₁ ha₂ h₁ h₂ h₃ h₄ hbad hcover)

end PolylogExtractors.Quartic

end

/-! ## Four moments suffice for every integral loss, including odd losses -/

section

open Classical
namespace PolylogExtractors.JointCells

variable {p : CellCase} {m : Mode} {A : Obs p}
  {Z : p.Trial m → ℕ} {keep : p.Trial m → Prop}

theorem precision (h : 4 ≤ p.H) : 28 + (p.u+p.r)*6 ≤ p.precision := by
  unfold CellCase.precision
  rw [Nat.mul_assoc]
  have a := Nat.mul_le_mul_right (scale p.n+p.u+p.r) h
  unfold scale at *
  omega

theorem quartic_precision (h : 4 ≤ p.H) {J s : ℝ} (hr : M p = J*s^2) :
    2^20 * J^2 * s^4 * (256 * M p^4 * ε p) ≤ 1 := by
  calc
    _ = 2^28 * M p^6 * ε p := by rw [hr]; ring
    _ ≤ 1 := by
      rw [M, ε, ← pow_mul, ← pow_add, ← mul_div_assoc, mul_one,
        div_le_one (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) (precision h)

theorem Law.four (h : Law p m A Z keep) (t : 4 ≤ p.H) :
    deficit A Z ≤ 1/(2*Real.sqrt (load p)) := by
  let J := (2:ℝ)^p.u
  let s := Real.sqrt (load p)
  let θ := 256*M p^4*ε p
  have hJ : 1 ≤ J := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hs : 1 ≤ s := Real.one_le_sqrt.mpr (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hr : load p = s^2 := (Real.sq_sqrt (by unfold load; positivity)).symm
  have hroom : M p = J*s^2 := by rw [← hr]; exact pow_add _ _ _
  have htol : 0 ≤ ε p := by unfold ε; positivity
  have hm : 1 ≤ M p := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hθ : ε p ≤ θ := le_mul_of_one_le_left htol
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hm))
  have hbad : (avg fun z => if keep z then (0:ℝ) else 1) ≤ 16*θ :=
    h.bad.trans (by linarith only [htol,hθ])
  have hb (z : p.Trial m) :
      0 ≤ CellTable.target p m A z ∧ CellTable.target p m A z ≤ M p := by
    rw [target_eq]
    exact mean_bounds _ _
  have weight (a : ℕ) : Weight (fun r : p.Row m => mean A r ^ a / M p ^ a) := by
    intro r
    obtain ⟨l,u⟩ := mean_bounds A r
    have hm₀ := pow_pos (zero_lt_one.trans_le hm) a
    rw [abs_of_nonneg (div_nonneg (pow_nonneg l _) hm₀.le),div_le_one hm₀]
    exact pow_le_pow_left₀ l u _
  obtain ⟨e₁,e₂,e₃,e₄⟩ := Quartic.poisson_moments Z (CellTable.target p m A) keep
    hm hb htol (fun j a _ hj _ => by
      simpa only [target_eq] using h.moment j (hj.trans t) _ (weight a))
  simp only [pow_one,sub_zero] at e₁
  have bound := Quartic.avg_pos_le (x := fun z => (Z z : ℝ)) (keep := keep)
    hJ hs ((total_mean A m).trans hr) (fun z => (hb z).1)
    (fun z => (hb z).2.trans_eq hroom) (fun _ => Nat.cast_nonneg _)
    hbad (quartic_precision t hroom) e₁ e₂ e₃ e₄
  change avg _ / load p ≤ 1/(2*s)
  rw [hr]
  exact (div_le_div_of_nonneg_right bound (sq_nonneg s)).trans_eq (by field_simp)

end PolylogExtractors.JointCells

end
