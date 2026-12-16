module

public import ADReturnProofs
public import ADExamples
public import ADTilt
import ADSharp
import ADWalsh

/-! # Inputs for the statements on returns and integer lifts

Concrete inputs for the four statements of `ApproximateDuality.lean`. The statements
`low` and `recordCost` are applied, through all their leading binders, to two independent
draws on `ZMod 2` conditioned to sum to zero, and their inner clauses are applied to concrete
blocks, forms, records and coset boxes with the required hypotheses proved. For `walsh` and
`rect`, the ordinary hypotheses are shown together at one input.

The conditioned laws are normalised weights (`tiltLaw`). The statements decide equality in a
general group classically, so equality in `ZMod 2` is decided classically
(`Classical.decEq`) in the specialised conclusions and in the conditioned laws.
-/

public section
noncomputable section

namespace ApproximateDuality.ReturnExamples

open ApproximateDuality.Return ApproximateDuality.Examples ApproximateDuality.Dependent

/-- Two independent `quarterBit` draws on `ZMod 2` (mass `3/4` at `0`) conditioned to sum to
zero: the weights `∏_j μ(z_j)` on the event `z_0 + z_1 = 0`, normalised. The return
probability is `5/8`, and the masses are `9/10` at `(0, 0)` and `1/10` at `(1, 1)`. -/
@[expose] def quarterReturn : Law (Fin 2 → ZMod 2) :=
  letI : DecidableEq (ZMod 2) := Classical.decEq _
  have hw : ∀ z : Fin 2 → ZMod 2,
      0 ≤ if ∑ j, z j = 0 then ∏ j, quarterBit.mass (z j) else 0 := fun z => by
    split_ifs
    · exact Finset.prod_nonneg fun j _ => quarterBit.nonneg _
    · exact le_rfl
  tiltLaw _ hw (Finset.sum_pos' (fun z _ => hw z) ⟨0, Finset.mem_univ _, by
    norm_num [quarterBit]⟩)

/-- Two independent differences `X_j - X_j'` of `quarterBit` draws, each with mass `5/8` at `0`
and `3/8` at `1`, conditioned to sum to zero. The return probability is `17/32`, and the
masses are `25/34` at `(0, 0)` and `9/34` at `(1, 1)`. -/
@[expose] def differenceReturn : Law (Fin 2 → ZMod 2) :=
  letI : DecidableEq (ZMod 2) := Classical.decEq _
  have hw : ∀ z : Fin 2 → ZMod 2, 0 ≤ if ∑ j, z j = 0 then
      ∏ j, ∑ x, quarterBit.mass x * quarterBit.mass (x - z j) else 0 := fun z => by
    split_ifs
    · exact Finset.prod_nonneg fun j _ =>
        Finset.sum_nonneg fun x _ => mul_nonneg (quarterBit.nonneg _) (quarterBit.nonneg _)
    · exact le_rfl
  tiltLaw _ hw (Finset.sum_pos' (fun z _ => hw z) ⟨0, Finset.mem_univ _, by
    norm_num [quarterBit, sum_zmod_two]⟩)

/-- The ordinary hypotheses of `walsh` hold together on the one-dimensional cube (`n = 1`) at
`ρ = 3/4`: the uniform law `bit`, the integer product matrix `product`, which agrees with the
dot product modulo two, and agreement with zero offsets on three of the four pairs
(`lift_example`). -/
theorem walsh_verified_input :
    0 < (3 / 4 : ℝ) ∧ (3 / 4 : ℝ) ≤ 1 ∧ (∀ x, bit.mass x = ((2 : ℝ) ^ 1)⁻¹) ∧
    (∀ x y, (product x y : ZMod 2) = dot x y) ∧
    (∃ s t : (Fin 1 → ZMod 2) → ℤ,
      3 / 4 ≤ ∑ x, ∑ y, if product x y = s x + t y then bit.mass x * bit.mass y else 0) :=
  ⟨lift_example.2.1, lift_example.2.2.1, fun x => by rw [bit_mass]; norm_num,
    fun x y => intCast_sum_val_mul_val x y, lift_example.2.2.2.2.2⟩

/-- `low` applied to two differences of `quarterBit` draws conditioned to return
(`differenceReturn`): the block clause for the block `A = {0}`, the bound for the form
`z_0` with `q = 2`, and the bound for the mean over all forms with `q = 2`. -/
theorem low_verified_input :
    letI : DecidableEq (ZMod 2) := Classical.decEq _
    let μ : Fin 2 → ZMod 2 → ℝ := fun _ z => ∑ x, quarterBit.mass x * quarterBit.mass (x - z)
    let ρ : ℝ := ∑ w : Fin 2 → ZMod 2, if ∑ j, w j = 0 then ∏ j, μ j (w j) else 0
    let d : ℝ := -bits ρ
    let A : Finset (Fin 2) := {0}
    let P : ZMod 2 → ℝ := fun x =>
      ∑ w : Fin 2 → ZMod 2, if ∑ j ∈ A, w j = x then ∏ j, μ j (w j) else 0
    let Q : ZMod 2 → ℝ := fun x =>
      ∑ w : Fin 2 → ZMod 2, if ∑ j ∈ Aᶜ, w j = x then ∏ j, μ j (w j) else 0
    let R : ZMod 2 → ℝ := fun x =>
      ∑ z, if ∑ j ∈ A, z j = x then differenceReturn.mass z else 0
    ((∀ x, P (-x) = P x) ∧ (∀ x, Q (-x) = Q x) ∧
      (∀ x, R x = (2 : ℝ) ^ d * P x * Q x) ∧
      -∑ x, R x * bits (R x) =
        d - ∑ x, R x * (bits (R x) - bits (P x)) - ∑ x, R x * (bits (R x) - bits (Q x)) ∧
      -∑ x, R x * bits (R x) ≤ d) ∧
    recordEntropy differenceReturn (fun z w =>
        ∑ j, ((![1, 0] : Fin 2 → Fin 2) j).val • z j =
          ∑ j, ((![1, 0] : Fin 2 → Fin 2) j).val • w j) ≤ (((2 : ℕ) : ℝ) - 1) * d ∧
    (∑ c : Fin 2 → Fin 2, recordEntropy differenceReturn
        (fun z w => ∑ j, (c j).val • z j = ∑ j, (c j).val • w j)) / (((2 : ℕ) : ℝ) ^ 2) ≤
      (((2 : ℕ) : ℝ) - 1) * d :=
  ⟨(low_verified (ZMod 2) 2 (fun _ => quarterBit) differenceReturn
      (fun _ => by rw [div_eq_mul_inv]; rfl)).1 {0},
    ((low_verified (ZMod 2) 2 (fun _ => quarterBit) differenceReturn
      (fun _ => by rw [div_eq_mul_inv]; rfl)).2 2 one_le_two).1 ![1, 0],
    ((low_verified (ZMod 2) 2 (fun _ => quarterBit) differenceReturn
      (fun _ => by rw [div_eq_mul_inv]; rfl)).2 2 one_le_two).2⟩

/-- `recordCost` applied to two `quarterBit` draws conditioned to return (`quarterReturn`) with
the record `L(z) = z_0`, at the record `l = 1` of mass `1/10`. On that record the returned
tuple is `(1, 1)`, so it lies in the cosets `1 + ⊥` of both entries. -/
theorem recordCost_verified_input :
    letI : DecidableEq (ZMod 2) := Classical.decEq _
    let orig : (Fin 2 → ZMod 2) → ℝ := fun w => ∏ j, quarterBit.mass (w j)
    let ρ : ℝ := ∑ w : Fin 2 → ZMod 2, if ∑ j, w j = 0 then orig w else 0
    let m : ZMod 2 → ℝ := fun l => ∑ w, if w 0 = l then quarterReturn.mass w else 0
    let D : ZMod 2 → ℝ := fun l => ∑ w, (if w 0 = l then quarterReturn.mass w else 0) / m l *
      (bits ((if w 0 = l then quarterReturn.mass w else 0) / m l) - bits (orig w))
    D 1 = -bits (ρ * m 1) ∧
    ∑ z, quarterReturn.mass z * D (z 0) = -bits ρ + recordEntropy quarterReturn
      (fun z w => z 0 = w 0) ∧
    -bits (∏ _j : Fin 2, cosetMass quarterBit ⊥ 1) ≤ D 1 := by
  have hm : letI : DecidableEq (ZMod 2) := Classical.decEq _
      0 < ∑ w : Fin 2 → ZMod 2, if w 0 = 1 then quarterReturn.mass w else 0 := by
    have hp (g : (Fin 2 → ZMod 2) → ℝ) :
        ∑ z, g z = g ![0, 0] + g ![0, 1] + (g ![1, 0] + g ![1, 1]) := by
      rw [← (finTwoArrowEquiv (ZMod 2)).symm.sum_comp g, Fintype.sum_prod_type]
      simp only [finTwoArrowEquiv_symm_apply, sum_zmod_two]
    norm_num +decide [hp, quarterReturn, tiltLaw, quarterBit, Fin.sum_univ_two,
      Fin.prod_univ_two]
  have hbox : ∀ w : Fin 2 → ZMod 2, w 0 = 1 → 0 < quarterReturn.mass w →
      ∀ j ∈ Finset.univ, w j - (fun _ => (1 : ZMod 2)) j ∈ (⊥ : AddSubgroup (ZMod 2)) := by
    intro w hw hpos j _
    have hs : w 0 + w 1 = 0 := by
      by_contra hs
      have h0 : quarterReturn.mass w = 0 := by
        simp [quarterReturn, tiltLaw, Fin.sum_univ_two, hs]
      exact hpos.ne' h0
    rw [hw] at hs
    simp only [AddSubgroup.mem_bot, sub_eq_zero]
    fin_cases j
    · exact hw
    · exact (by decide : ∀ a : ZMod 2, 1 + a = 0 → a = 1) _ hs
  exact ⟨(recordCost_verified (ZMod 2) 2 (fun _ => quarterBit) quarterReturn
      (fun _ => by rw [div_eq_mul_inv]; rfl) (ZMod 2) (fun w => w 0)).1 1 hm,
    (recordCost_verified (ZMod 2) 2 (fun _ => quarterBit) quarterReturn
      (fun _ => by rw [div_eq_mul_inv]; rfl) (ZMod 2) (fun w => w 0)).2.1,
    (recordCost_verified (ZMod 2) 2 (fun _ => quarterBit) quarterReturn
      (fun _ => by rw [div_eq_mul_inv]; rfl) (ZMod 2) (fun w => w 0)).2.2 1 hm ⊥
      Finset.univ (fun _ => 1) hbox⟩

/-- The ordinary hypotheses of `rect` hold together at `q = 2`, `t = 2`, `F = ZMod 2` and
`η = 1` (`compression_example`), with the laws `p_j = quarterBit` and the conditioned law
`differenceReturn` of their differences, whose masses are given by the return equation. -/
theorem rect_verified_input :
    2 ≤ (2 : ℕ) ∧ 1 ≤ (2 : ℕ) ∧ (∀ x : ZMod 2, 2 • x = 0) ∧ 0 < (1 : ℝ) ∧ (1 : ℝ) ≤ 1 ∧
      letI : DecidableEq (ZMod 2) := Classical.decEq _
      let μ : Fin 2 → ZMod 2 → ℝ := fun _ z =>
        ∑ x, quarterBit.mass x * quarterBit.mass (x - z)
      let ρ : ℝ := ∑ w : Fin 2 → ZMod 2, if ∑ j, w j = 0 then ∏ j, μ j (w j) else 0
      ∀ z, differenceReturn.mass z = (if ∑ j, z j = 0 then ∏ j, μ j (z j) else 0) / ρ :=
  ⟨compression_example.2.1, compression_example.2.2.1, compression_example.2.2.2.1,
    compression_example.2.2.2.2.1, compression_example.2.2.2.2.2.1,
    fun _ => by rw [div_eq_mul_inv]; rfl⟩

theorem walsh_applied :
    ∃ c : ℝ, 0 < c ∧ c ≤ ((product.map (fun a => (a : ℚ))).rank : ℝ) := by
  obtain ⟨h₀, h₁, hu, hparity, hagree⟩ := walsh_verified_input
  obtain ⟨c, hc, h⟩ := walsh_verified (3 / 4) h₀ h₁
  exact ⟨c, hc, by simpa using h 1 bit hu product hparity hagree⟩

/-- Bound the mean logarithm of subgroup size after conditioning the two differences. -/
theorem rect_applied :
    letI : DecidableEq (ZMod 2) := Classical.decEq _
    let μ : ZMod 2 → ℝ := fun z => ∑ x, quarterBit.mass x * quarterBit.mass (x - z)
    let ρ : ℝ := ∑ w : Fin 2 → ZMod 2, if ∑ j, w j = 0 then ∏ j, μ (w j) else 0
    ∃ B : (Fin 2 → ZMod 2) → AddSubgroup (ZMod 2),
      ∑ z, differenceReturn.mass z * logSize (B z) ≤ 2 * -bits ρ := by
  obtain ⟨_, _, h⟩ := rect_verified
  obtain ⟨hq, ht, kill, h₀, h₁, hr⟩ := rect_verified_input
  obtain ⟨B, _, hb, _⟩ := h 2 2 hq ht _ kill (fun _ => quarterBit) 1 h₀ h₁ differenceReturn hr
  refine ⟨B, ?_⟩
  norm_num at hb ⊢
  exact hb

end ApproximateDuality.ReturnExamples
