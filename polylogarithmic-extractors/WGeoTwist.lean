module

public import WGeoGrid

import OAITensorPriceBasic
import WGeoEnergy

/-! # A simultaneous bound for all grid branches -/

public section

open Classical OAI.NumberTheory.Transcendence.Tensor

namespace WalshRank.Bridge.Grid

private local instance boardFintype (X : Type) [Fintype X] (r : ℕ) : Fintype (Board X r) :=
  instFintypeProd (Ends X r) (Ropes X r)

private theorem grid_index_count (A : Type) [AddCommGroup A] [Fintype A] (r m : ℕ) :
    (Fintype.card (Cell r → Bool) : ℝ) * Fintype.card (Board (Fin m → A) r) =
      (2 : ℝ) ^ ((r : ℝ) * r + 20 * bits A * r * m) := by
  rw [← rpow_bits (Cell r → Bool), ← rpow_bits (Board (Fin m → A) r),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  simp only [Board, Ends, Ropes, Line, Cell, Gate, Pair, bits_prod, bits_fun, bits_bool,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem branch_mass_le {X : Type} [Fintype X] {r : ℕ}
    (f : Bool → PhaseMat X) (a : ℝ) (m : ℕ) (e : Cell r → Bool)
    (hg : mass2 (f false) ≤ 4) (hb : mass2 (f true) ≤ (2 : ℝ) ^ (-2 * a * m)) :
    (∏ c, mass2 (f (e c))) ≤ (2 : ℝ) ^ (2 * (r : ℝ) * r - 2 * a * m * bad e) := by
  let penalty (c : Cell r) : ℝ := if e c = true then 2 * a * m else 0
  have hsum : (∑ c, penalty c) = 2 * a * m * bad e := by
    simp only [penalty, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, bad]
    ring
  calc
    (∏ c, mass2 (f (e c))) ≤ ∏ c, (2 : ℝ) ^ (2 - penalty c) := by
      refine Finset.prod_le_prod₀ (fun c _ => Finset.sum_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => sq_nonneg ‖f (e c) i j‖) ?_
      intro c _
      cases he : e c
      · norm_num [penalty, he, Real.rpow_two]
        exact hg
      · simp only [penalty, he, ite_true]
        exact hb.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
    _ = (2 : ℝ) ^ (2 * (r : ℝ) * r - 2 * a * m * bad e) := by
      rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2), Finset.sum_sub_distrib, hsum]
      congr 1
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Cell, Fintype.card_prod,
        Fintype.card_fin, Nat.cast_mul]
      ring

theorem choose_twist {A : Type} [AddCommGroup A] [Fintype A]
    {r m : ℕ} [NeZero r] (hrm : r ≤ m)
    (b : Walsh (Fin m → A)) (f : Bool → PhaseMat (Fin m → A))
    {a : ℝ}
    (hg : mass2 (f false) ≤ 4)
    (hb : mass2 (f true) ≤ (2 : ℝ) ^ (-2*a*m)) :
    ∃ σ : Path (Fin m → A) r, ∀ (e : Cell r → Bool) (z : Board (Fin m → A) r),
      ‖run b (branch b f σ e) z‖ ≤ (2:ℝ) ^ ((10*bits A+2)*r*m - a*m*bad e) := by
  let target (e : Cell r → Bool) : ℝ := (2 : ℝ) ^ ((10 * bits A + 2) * r * m - a * m * bad e)
  let normalized (σ : Path (Fin m → A) r) (e : Cell r → Bool) (z : Board (Fin m → A) r) : ℝ :=
    ‖run b (branch b f σ e) z‖ ^ 2 / target e ^ 2
  let cap : ℝ := (2 : ℝ) ^ (-((r : ℝ) * r + 20 * bits A * r * m))
  have htwo : (0 : ℝ) < 2 := by norm_num
  have target_pos (e : Cell r → Bool) : 0 < target e := Real.rpow_pos_of_pos htwo _
  have hmass (e : Cell r → Bool) : (∏ c, mass2 (f (e c))) ≤ cap * target e ^ 2 := by
    refine (branch_mass_le f a m e hg hb).trans ?_
    dsimp [cap, target]
    rw [← Real.rpow_natCast, ← Real.rpow_mul htwo.le, ← Real.rpow_add htwo]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hcells : (r : ℝ) * r ≤ (r : ℝ) * m :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hrm) (Nat.cast_nonneg r)
    norm_num only [Nat.cast_ofNat]
    nlinarith only [hcells]
  -- Apply the energy bound with the inverse squared target as the weight.
  have hcolumn (e : Cell r → Bool) (z : Board (Fin m → A) r) :
      (∑ σ, normalized σ e z) ≤ (Fintype.card (Path (Fin m → A) r) : ℝ) * cap := by
    dsimp only [normalized]
    rw [← Finset.sum_div]
    apply (div_le_iff₀ (sq_pos_of_pos (target_pos e))).2
    calc
      _ ≤ (Fintype.card (Path (Fin m → A) r) : ℝ) * ∏ c, mass2 (f (e c)) := grid_energy b f e z
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hmass e) (Nat.cast_nonneg _)
  have htotal : (∑ σ, ∑ e, ∑ z, normalized σ e z) ≤ (Fintype.card (Path (Fin m → A) r) : ℝ) := by
    rw [Finset.sum_comm]
    calc
      (∑ e, ∑ σ, ∑ z, normalized σ e z) = ∑ e, ∑ z, ∑ σ, normalized σ e z :=
        Finset.sum_congr rfl fun e _ => Finset.sum_comm
      _ ≤ ∑ _ : Cell r → Bool, ∑ _ : Board (Fin m → A) r,
          (Fintype.card (Path (Fin m → A) r) : ℝ) * cap :=
        Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun z _ => hcolumn e z
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← mul_assoc, grid_index_count]
        calc
          _ = (Fintype.card (Path (Fin m → A) r) : ℝ) *
              ((2 : ℝ) ^ ((r : ℝ) * r + 20 * bits A * r * m) * cap) := by ac_rfl
          _ = _ := by
            dsimp only [cap]
            rw [← Real.rpow_add htwo, add_neg_cancel, Real.rpow_zero, mul_one]
  have hsum_one : (∑ _ : Path (Fin m → A) r, (1 : ℝ)) = Fintype.card (Path (Fin m → A) r) := by
    simp
  obtain ⟨σ, _, hσ⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty
    (htotal.trans_eq hsum_one.symm)
  refine ⟨σ, fun e z => ?_⟩
  have hnonneg (e' : Cell r → Bool) (z' : Board (Fin m → A) r) : 0 ≤ normalized σ e' z' :=
    div_nonneg (sq_nonneg _) (sq_nonneg _)
  have hterm : normalized σ e z ≤ 1 := calc
    normalized σ e z ≤ ∑ z', normalized σ e z' :=
      Finset.single_le_sum (fun z' _ => hnonneg e z') (Finset.mem_univ z)
    _ ≤ ∑ e', ∑ z', normalized σ e' z' :=
      Finset.single_le_sum (fun e' _ => Finset.sum_nonneg fun z' _ => hnonneg e' z')
        (Finset.mem_univ e)
    _ ≤ 1 := hσ
  apply (sq_le_sq₀ (norm_nonneg _) (target_pos e).le).mp
  exact ((div_le_iff₀ (sq_pos_of_pos (target_pos e))).mp hterm).trans_eq (one_mul _)

end WalshRank.Bridge.Grid
