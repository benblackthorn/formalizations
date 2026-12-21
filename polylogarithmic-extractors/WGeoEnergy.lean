module

public import WGeoGrid

/-! # Energy of the grid branches -/

public section

noncomputable section

open Classical OAI.NumberTheory.Transcendence.Tensor

namespace WalshRank.Bridge.Grid

variable {A : Type} [AddCommGroup A] {r : ℕ}

private def increments (x : Entry A r) (w : Path A r) : Path A r :=
  fun c => enter x w c + w c

private theorem increments_injective (x : Entry A r) :
    Function.Injective (increments x) := by
  intro w v h
  -- Each incoming label comes from the boundary or a cell with smaller index sum.
  have agree : ∀ n : ℕ, ∀ c : Cell r, c.1.val + c.2.val = n → w c = v c := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro c hc
      have hin : enter x w c = enter x v c := by
        apply Prod.ext
        · by_cases hi : 0 < c.1.val
          · simp only [enter, dite_eq_left hi]
            exact congrArg Prod.fst (ih (c.1.val - 1 + c.2.val) (by omega)
              (⟨c.1.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) c.1.isLt⟩, c.2) rfl)
          · simp [enter, hi]
        · by_cases hj : 0 < c.2.val
          · simp only [enter, dite_eq_left hj]
            exact congrArg Prod.snd (ih (c.1.val + (c.2.val - 1)) (by omega)
              (c.1, ⟨c.2.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) c.2.isLt⟩) rfl)
          · simp [enter, hj]
      have hinc : enter x w c + w c = enter x v c + v c := congrFun h c
      rw [hin] at hinc
      exact add_left_cancel hinc
  exact funext fun c => agree _ c rfl

variable [Fintype A]

private def pairTwist (b : Walsh A) (u s : Pair A) : ℂ :=
  b.chi u.1 s.1 * b.chi u.2 s.2

private def twist (b : Walsh A) (u σ : Path A r) : ℂ :=
  ∏ c, pairTwist b (u c) (σ c)

private theorem twist_star (b : Walsh A) (u σ : Path A r) :
    star (twist b u σ) = twist b u σ := by
  simp [twist, pairTwist, star_prod, star_mul', b.star_eq]

private theorem sum_chi_overlap (b : Walsh A) (x y : A) :
    (∑ s : A, b.chi x s * b.chi y s) = if x = y then (Fintype.card A : ℂ) else 0 := by
  simp_rw [← b.add, b.delta, b.add_eq_zero_iff]

private theorem sum_pair_overlap (b : Walsh A) (u v : Pair A) :
    (∑ s : Pair A, pairTwist b u s * pairTwist b v s) =
      if u = v then (Fintype.card (Pair A) : ℂ) else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [pairTwist, mul_mul_mul_comm (b.chi u.1 _) (b.chi u.2 _),
    ← Finset.mul_sum, ← Finset.sum_mul, sum_chi_overlap]
  by_cases h₁ : u.1 = v.1 <;> by_cases h₂ : u.2 = v.2 <;>
    simp [Prod.ext_iff, h₁, h₂, Fintype.card_prod]

private theorem sum_twist_overlap (b : Walsh A) (u v : Path A r) :
    (∑ σ : Path A r, twist b u σ * twist b v σ) =
      if u = v then (Fintype.card (Path A r) : ℂ) else 0 := by
  by_cases huv : u = v
  · subst v
    rw [ite_eq_left rfl]
    simp only [twist, ← Finset.prod_mul_distrib, pairTwist, mul_mul_mul_comm,
      b.sq, mul_one, Finset.prod_const_one, Finset.sum_const, Finset.card_univ, nsmul_one]
  · rw [ite_eq_right huv]
    simp only [twist, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun c (s : Pair A) => pairTwist b (u c) s * pairTwist b (v c) s)]
    have hcell : ∃ c : Cell r, u c ≠ v c := by
      by_contra! hall
      exact huv (funext hall)
    obtain ⟨c, hc⟩ := hcell
    exact Finset.prod_eq_zero (Finset.mem_univ c) (by rw [sum_pair_overlap, ite_eq_right hc])

private theorem sum_twist_sq_norm (b : Walsh A) (θ : Path A r → Path A r)
    (hθ : Function.Injective θ) (D : Path A r → ℂ) :
    (∑ σ : Path A r, ‖∑ w, D w * twist b (θ w) σ‖ ^ 2) =
      (Fintype.card (Path A r) : ℝ) * ∑ w, ‖D w‖ ^ 2 := by
  have cast_sq (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * star z := (Complex.mul_conj' z).symm
  apply Complex.ofReal_injective
  push_cast
  calc
    _ = ∑ σ : Path A r, ∑ w, ∑ v,
        (D w * star (D v)) * (twist b (θ w) σ * twist b (θ v) σ) := by
      simp_rw [cast_sq, star_sum, star_mul', twist_star, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun w _ =>
        Finset.sum_congr rfl fun v _ => ?_
      ring
    _ = ∑ w, ∑ v, (D w * star (D v)) *
        ∑ σ : Path A r, twist b (θ w) σ * twist b (θ v) σ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp_rw [sum_twist_overlap, hθ.eq_iff, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, ← cast_sq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun w _ => mul_comm _ _

variable [NeZero r]

private def weight (b : Walsh A) (f : Bool → PhaseMat A)
    (e : Cell r → Bool) (z : Board A r) (w : Path A r) : ℂ :=
  if leave w = finish z.1 then
    (adjust b z.1 * straight A r z.2) *
      ∏ c, b.chi (w c).1 (w c).2 *
        f (e c) (increments (start z.1) w c).1 (increments (start z.1) w c).2
  else 0

private theorem run_eq_twist_sum (b : Walsh A) (f : Bool → PhaseMat A)
    (e : Cell r → Bool) (z : Board A r) (σ : Path A r) :
    run b (branch b f σ e) z =
      ∑ w, weight b f e z w * twist b (increments (start z.1) w) σ := by
  unfold run
  rw [mul_right_comm, score, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : leave w = finish z.1
  · rw [ite_eq_left hw, weight, ite_eq_left hw, twist,
      mul_assoc (adjust b z.1 * straight A r z.2), ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun c _ => ?_
    simp only [branch, cross, atCell, increments, pairTwist, Prod.fst_add, Prod.snd_add, mul_assoc]
  · simp [weight, hw]

omit [AddCommGroup A] [Fintype A] [NeZero r] in
private theorem norm_straight_le_one (v : Ropes A r) : ‖straight A r v‖ ≤ 1 := by
  rw [straight, Complex.norm_prod]
  refine Finset.prod_le_one₀ (fun l _ => norm_nonneg _) fun l _ => ?_
  unfold wire
  split <;> simp

private theorem weight_sq_le (b : Walsh A) (f : Bool → PhaseMat A)
    (e : Cell r → Bool) (z : Board A r) (w : Path A r) :
    ‖weight b f e z w‖ ^ 2 ≤
      ∏ c, ‖f (e c) (increments (start z.1) w c).1 (increments (start z.1) w c).2‖ ^ 2 := by
  rw [Finset.prod_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  by_cases hw : leave w = finish z.1
  · simp only [weight, ite_eq_left hw, norm_mul, adjust, b.unit, one_mul, Complex.norm_prod]
    exact mul_le_of_le_one_left (by positivity) (norm_straight_le_one z.2)
  · simp only [weight, ite_eq_right hw, norm_zero]
    positivity

theorem grid_energy {A : Type} [AddCommGroup A] [Fintype A] {r : ℕ} [NeZero r]
    (b : Walsh A) (f : Bool → PhaseMat A)
    (e : Cell r → Bool) (z : Board A r) :
    (∑ σ : Path A r, ‖run b (branch b f σ e) z‖ ^ 2) ≤
       (Fintype.card (Path A r) : ℝ) * ∏ c, mass2 (f (e c)) := by
  have hθ := increments_injective (start z.1)
  have hbij : Function.Bijective (increments (start z.1)) :=
    ⟨hθ, Finite.surjective_of_injective hθ⟩
  simp_rw [run_eq_twist_sum]
  rw [sum_twist_sq_norm b _ hθ]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    (∑ w, ‖weight b f e z w‖ ^ 2) ≤
        ∑ w : Path A r,
          ∏ c, ‖f (e c) (increments (start z.1) w c).1 (increments (start z.1) w c).2‖ ^ 2 :=
      Finset.sum_le_sum fun w _ => weight_sq_le b f e z w
    _ = ∑ u : Path A r, ∏ c, ‖f (e c) (u c).1 (u c).2‖ ^ 2 :=
      hbij.sum_comp (fun u => ∏ c, ‖f (e c) (u c).1 (u c).2‖ ^ 2)
    _ = ∏ c, mass2 (f (e c)) := by
      rw [← Fintype.prod_sum (fun c (s : Pair A) => ‖f (e c) s.1 s.2‖ ^ 2)]
      exact Finset.prod_congr rfl fun c _ => Fintype.sum_prod_type _

end WalshRank.Bridge.Grid
