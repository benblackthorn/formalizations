module

public import BHC5GaugeLimit
public import BHC5SignedDecay

public section

/-! Conditional ordinary tower law at one fixed positive q. The input seed
sequences are normalized by 100^r. The lifted full defects are unnormalized.
Their real-valued moment identifications are hypotheses, not projections
to real parts of arbitrary complex moments. No assertion that m = 1. -/

noncomputable section
open Filter
open scoped Topology
namespace Butson.SheetMeasure

variable {D P : Type*} [Group D] [Group P] [Fintype P]

/-- Seed and lifted moment comparison with a strict gap off the identity sheet. -/
structure Ordinary (L : Subgroup (D × P)) (a : D → ℂ) (τ : P → ℂ)
    (μ : (L → ℂ) → ℂ) (ν : (D → ℂ) → ℂ) (q d : ℕ)
    (S F : ℕ → ℝ) (A : ℝ) : Prop where
  /-- Decomposition and domination of the two averaging functionals. -/
  pieces : Pieces L a τ μ ν
  /-- The normalized seed trace is bounded by one on the projection of the lift. -/
  bounded : ∀ x : L, ‖a x.1.1‖ ≤ 1
  /-- The trace modulus is uniformly below one when the base point misses the identity sheet. -/
  gap : ∃ η : ℝ, 0 ≤ η ∧ η < 1 ∧ ∀ x : L, (x.1.1, (1 : P)) ∉ L → ‖a x.1.1‖ ≤ η
  /-- The normalized lifted sequence is represented by the product trace moment. -/
  lifted : ∀ r, algebraMap ℝ ℂ (F r / peak q r) = μ (paired L a τ r)
  /-- The base sequence is represented by the seed trace moment. -/
  seed : ∀ r, algebraMap ℝ ℂ (S r) = ν (seedPower a r)
  /-- Rescaling the seed sequence by `r^(d/2)` gives the coefficient `A` in the limit. -/
  limit : Tendsto (fun r => weight d r * S r) atTop (𝓝 A)
  /-- The seed coefficient is strictly positive. -/
  positive : 0 < A

variable {q : ℕ} {a : D → ℂ} {τ : P → ℂ} {T : P}

theorem Ordinary.profile {L : Subgroup (D × P)} {μ : (L → ℂ) → ℂ} {ν : (D → ℂ) → ℂ}
    {d : ℕ} {F S : ℕ → ℝ} {A : ℝ} (h : Ordinary L a τ μ ν q d S F A)
    (clock : Clock T q τ) : Profile q d F (A / (Nat.card (vertical L) : ℝ)) := by
  let k := Nat.card (vertical L)
  let e := fun r => ‖μ (paired L a τ r) - ν (seedPower a r) / (k : ℂ)‖
  obtain ⟨η, h₀, h₁, gap⟩ := h.gap
  have small : Tendsto (fun r => weight d r * e r) atTop (𝓝 0) :=
    h.pieces.negligible clock h.bounded h₀ h₁ gap d
  have control (r : ℕ) : |F r / peak q r - S r / (k : ℝ)| ≤ e r := by
    have eq : algebraMap ℝ ℂ (F r / peak q r - S r / (k : ℝ)) =
        μ (paired L a τ r) - ν (seedPower a r) / (k : ℂ) := by
      rw [map_sub, h.lifted, map_div₀, h.seed, map_natCast]
    dsimp only [e]
    rw [← eq]
    exact Complex.abs_re_le_norm ((F r / peak q r - S r / (k : ℝ) : ℝ) : ℂ)
  have delta : Tendsto (fun r => weight d r * (F r / peak q r - S r / (k : ℝ)))
      atTop (𝓝 0) := by
    have lower := small.neg
    rw [neg_zero] at lower
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le lower small ?_ ?_
    · intro r
      change -(weight d r * e r) ≤ _
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (abs_le.mp (control r)).1 (weight_nonneg d r)
    · intro r
      exact mul_le_mul_of_nonneg_left (abs_le.mp (control r)).2 (weight_nonneg d r)
  have result := delta.add (h.limit.div_const (k : ℝ))
  rw [zero_add] at result
  unfold Profile
  apply result.congr
  intro r
  rw [mul_sub, mul_div_assoc, sub_add_cancel]

/-- C and G are the lifts, with the same seed trace and same clock. S and R
are the two normalized seed sequences; X and Y are the lifted real and
rational full defects. The seed constant B/A precedes the choice of divisor. -/
theorem ordinary_law {C G : Subgroup (D × P)}
    {μC : (C → ℂ) → ℂ} {μG : (G → ℂ) → ℂ} {νC νG : (D → ℂ) → ℂ}
    {c g : ℕ} {S R X Y : ℕ → ℝ} {A B : ℝ}
    (clock : Clock T q τ) (sub : C ≤ G)
    (cyclic : Ordinary C a τ μC νC q c S X A)
    (joint : Ordinary G a τ μG νG q g R Y B) :
    0 < B / A ∧ ∃ m : ℕ, 0 < m ∧ m ∣ q ∧
      Nat.card (vertical G) = Nat.card (vertical C) * m ∧
      (∀ᶠ r in atTop, 0 < X r ∧ 0 < primed q X r) ∧
      Share c g X Y ((B / A) / (m : ℝ)) ∧
      Share c g (primed q X) (primed q Y) ((B / A) / (m : ℝ)) := by
  obtain ⟨m, pos, divides, factor⟩ := (divisor sub clock.size).2.2
  have hq : 0 < q := by rw [← clock.size]; exact Nat.card_pos
  have hk : 0 < (Nat.card (vertical C) : ℝ) := by
    exact_mod_cast (show 0 < Nat.card (vertical C) from Nat.card_pos)
  have ac := div_pos cyclic.positive hk
  have pc := cyclic.profile clock
  have pg := joint.profile clock
  have pc' := pc.dephase hq
  have pg' := pg.dephase hq
  have amplitude : (B / (Nat.card (vertical G) : ℝ)) / (A / (Nat.card (vertical C) : ℝ)) =
      (B / A) / (m : ℝ) := by
    have hn : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt pos)
    have hA := ne_of_gt cyclic.positive
    have hC := ne_of_gt hk
    rw [factor, Nat.cast_mul]
    field_simp
  have raw := pc.share pg hq ac
  have dephased := pc'.share pg' hq ac
  rw [amplitude] at raw dephased
  exact ⟨div_pos joint.positive cyclic.positive, m, pos, divides, factor,
    (pc.eventual_pos ac).and (pc'.eventual_pos ac), raw, dephased⟩

end Butson.SheetMeasure
end
