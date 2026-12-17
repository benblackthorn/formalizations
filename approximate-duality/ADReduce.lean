module

public import ADCharacters
public import ADImage
public import ADDescent
public import ADShortcut

/-! The subgroup descent for weighted bias at least two to the minus h, h ≥ 1. -/

public section
noncomputable section

namespace ApproximateDuality

open Classical

/-- The 3/4 consequence of the entropy estimate needed on both quotient groups. -/
@[expose] def spreadAt (q : ℕ) (C : ℝ) : Prop :=
  ∀ (G : Type) [Fintype G] [AddCommGroup G], (∀ x : G, q • x = 0) →
    ∀ (p : Law G) (a : ℝ) (t : ℕ), 0 < a → a ≤ 1 → hasSlope p a →
    (q : ℝ) ^ C / a ≤ t →
    3 * bits (Fintype.card G) / 4 ≤ -bits (∑ z, sumMass (fun _ : Fin t => p) z ^ 2)

/-- For binary groups, compression suffices for the required spread. -/
theorem binary_spreadAt (hc : compression) : ∃ C : ℝ, 0 ≤ C ∧ spreadAt 2 C := by
  obtain ⟨K, hK, h⟩ := binary_spread hc
  refine ⟨bits K, bits_nonneg hK, ?_⟩
  intro G _ _ kill p a t ha _ hp ht
  norm_num only [Nat.cast_ofNat] at ht
  rw [rpow_bits (zero_lt_one.trans_le hK), div_le_iff₀ ha] at ht
  exact h G kill p a t ha hp ht

variable {G D : Type} [Fintype G] [Fintype D] [AddCommGroup G] [AddCommGroup D]

/-- A lower bound on weighted bias and sufficient slope force a drop in log size. -/
theorem shrink {q : ℕ} {A h n : ℝ} (hq : 2 ≤ q) (hA : 0 ≤ A) (hs : spreadAt q A)
    (hh : 1 ≤ h) (hn : h ≤ n)
    (ha : (q : ℝ) ^ (A + 4) * Real.sqrt (h/n) < 1)
    (kill : ∀ x : G, q • x = 0) {e : G → D → ℂ} (he : perfect e)
    (p : Law G) (r : Law D) (f : G → ℂ) (g : D → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1)
    (hp : hasSlope p ((q : ℝ) ^ (A + 4) * Real.sqrt (h/n)))
    (hr : hasSlope r ((q : ℝ) ^ (A + 4) * Real.sqrt (h/n)))
    (hb : (2 : ℝ) ^ (-(h + 1)) ≤ ‖∑ x, ∑ y, (p.mass x : ℂ) * r.mass y * f x * g y * e x y‖) :
    bits (Fintype.card G) ≤ n / 2 := by
  let a := (q : ℝ) ^ (A + 4) * Real.sqrt (h/n)
  let t := 2 * ⌈((q : ℝ) ^ A / a) / 2⌉₊
  have hq' : 2 ≤ (q : ℝ) := by exact_mod_cast hq
  have ha' : 0 < a := by
    have : 0 < h := by linarith
    have : 0 < n := by linarith
    unfold a
    positivity
  obtain ⟨heven, hlo, hhi⟩ := even_length hq' hA hh hn ha
  have hX := hs G kill p a t ha' ha.le hp hlo
  have hY := hs D (he.nsmul_eq_zero kill) r a t ha' ha.le hr hlo
  rw [← he.card_eq] at hY
  refine (he.bits_card_le p r f g hf hg heven heven hX hY hb).trans ?_
  rw [mul_assoc, ← sq]
  exact hhi

/-- Restrict the pairing to two translated subgroups and absorb the three extra
phases into the weights before passing to the quotient. -/
theorem quotient_bias {e : G → D → ℂ} (he : perfect e) (H : AddSubgroup G)
    (K : AddSubgroup D) (x : G) (y : D) (u : Law H) (v : Law K)
    (f : G → ℂ) (g : D → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) (hg : ∀ w, ‖g w‖ ≤ 1) :
    let π := QuotientAddGroup.mk' ((he.annLeft K).addSubgroupOf H)
    let ρ := QuotientAddGroup.mk' ((he.annRight H).addSubgroupOf K)
    ∃ (F : _ → ℂ) (J : _ → ℂ), (∀ z, ‖F z‖ ≤ 1) ∧ (∀ w, ‖J w‖ ≤ 1) ∧
      ∑ z, ∑ w, ((imageLaw u π).mass z : ℂ) * (imageLaw v ρ).mass w * F z * J w *
        he.quotPairing H K z w =
      ∑ z : H, ∑ w : K, (u.mass z : ℂ) * v.mass w *
        (f (x + z) * g (y + w) * e (x + z) (y + w)) := by
  intro π ρ
  let f' := fun z : H => f (x + z) * e x y * e z y
  let g' := fun w : K => g (y + w) * e x w
  have hf' : ∀ z, ‖f' z‖ ≤ 1 := fun z => by
    simpa only [f', norm_mul, he.norm_eq, mul_one] using hf (x + z)
  have hg' : ∀ w, ‖g' w‖ ≤ 1 := fun w => by
    simpa only [g', norm_mul, he.norm_eq, mul_one] using hg (y + w)
  refine ⟨pushWeight u π f', pushWeight v ρ g', norm_pushWeight_le u π f' hf',
      norm_pushWeight_le v ρ g' hg', ?_⟩
  rw [bias_push]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
  have hr : he.quotPairing H K (π z) (ρ w) = e z w := he.quotPairing_mk _ _ _ _
  rw [hr, he.add_add]
  unfold f' g'
  ring

end ApproximateDuality
