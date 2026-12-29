module

public import BHC5SheetMeasure
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.SpecificLimits.Normed

public section

/-! Ordinary moments, normalized before taking powers. The exact clock
trace, compact lift, normalized Haar identities and a uniform seed gap
on the indicated complement are inputs. No positivity of signed traces. -/

noncomputable section
open Filter
open scoped Topology
namespace Butson.SheetMeasure

variable {D P : Type*} [Group D] [Group P] [Fintype P]

/-- τ is the clock trace divided by q², not the raw trace. -/
structure Clock (T : P) (q : ℕ) (τ : P → ℂ) : Prop where
  /-- The finite Fourier group has order `q`. -/
  size : Nat.card P = q
  /-- Powers with exponents below `q` cover the whole Fourier group. -/
  cover : ∀ t : P, ∃ s : ℕ, s < q ∧ T ^ s = t
  /-- The normalized trace of power `s` is `gcd(s,q)/q` for exponents below the order. -/
  trace : ∀ s : ℕ, s < q →
    (q : ℂ) ^ 2 * τ (T ^ s) = (q : ℂ) * (Nat.gcd s q : ℂ)

private theorem proper {s q : ℕ} (pos : 0 < s) (lt : s < q) :
    2 * Nat.gcd s q ≤ q := by
  have low := Nat.le_of_dvd pos (Nat.gcd_dvd_left s q)
  obtain ⟨d, hd⟩ := Nat.gcd_dvd_right s q
  have ge : 2 ≤ d := by
    cases d with
    | zero =>
      have q0 : q = 0 := hd.trans (mul_zero _)
      exact (ne_of_gt (lt_trans pos lt) q0).elim
    | succ d =>
      cases d with
      | zero =>
        have qg : q = Nat.gcd s q := hd.trans (mul_one _)
        exact (not_le_of_gt lt (qg.le.trans low)).elim
      | succ d =>
        exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le d))
  calc
    2 * Nat.gcd s q ≤ d * Nat.gcd s q := Nat.mul_le_mul_right _ ge
    _ = q := (mul_comm _ _).trans hd.symm

variable {T : P} {q : ℕ} {τ : P → ℂ}

omit [Fintype P] in
theorem Clock.bound (c : Clock T q τ) :
    τ 1 = 1 ∧ ∀ t : P, t ≠ 1 → ‖τ t‖ ≤ 1 / 2 := by
  have pos : 0 < q := by
    obtain ⟨s, hs, _⟩ := c.cover 1
    exact lt_of_le_of_lt (Nat.zero_le s) hs
  have nq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt pos)
  constructor
  · have e := c.trace 0 pos
    rw [pow_zero, Nat.gcd_zero_left, pow_two] at e
    exact mul_left_cancel₀ (mul_ne_zero nq nq) (e.trans (mul_one _).symm)
  intro t ht
  obtain ⟨s, hs, eq⟩ := c.cover t
  have hpos : 0 < s := Nat.pos_of_ne_zero (by
    intro hz
    exact ht (eq.symm.trans (by rw [hz, pow_zero])))
  have scaled : τ t * (q : ℂ) = (Nat.gcd s q : ℂ) := by
    apply mul_left_cancel₀ nq
    calc
      _ = (q : ℂ) ^ 2 * τ (T ^ s) := by rw [eq]; ring
      _ = _ := c.trace s hs
  have mag : ‖τ t‖ * (q : ℝ) = (Nat.gcd s q : ℝ) := by
    simpa only [Complex.norm_mul, Complex.norm_natCast] using
      congrArg (fun z : ℂ => ‖z‖) scaled
  have pq : 0 < (q : ℝ) := by exact_mod_cast pos
  have twice : 2 * (Nat.gcd s q : ℝ) ≤ (q : ℝ) := by exact_mod_cast proper hpos hs
  rw [(eq_div_iff (ne_of_gt pq)).mpr mag]
  apply (div_le_iff₀ pq).mpr
  linarith

/-- Ordinary trace power of the seed function. -/
@[expose] def seedPower (a : D → ℂ) (r : ℕ) (g : D) := (a g) ^ r

/-- Ordinary power of the product of the two normalized traces. -/
@[expose] def paired (L : Subgroup (D × P)) (a : D → ℂ) (τ : P → ℂ) (r : ℕ) (x : L) :=
  (a x.1.1 * τ x.1.2) ^ r

/-- Remainder of the lifted trace power after subtracting the identity-sheet contribution. -/
@[expose] def off (L : Subgroup (D × P)) (a : D → ℂ) (τ : P → ℂ) (r : ℕ) (x : L) :=
  paired L a τ r x - part L (seedPower a r) 1 x

/-- Portion of the seed trace power away from the identity sheet. -/
@[expose] def away (L : Subgroup (D × P)) (a : D → ℂ) (r : ℕ) (g : D) :=
  seedPower a r g - cut L (seedPower a r) g

/-- a is the seed trace divided by its full phase dimension. Test only
the indicated integrals. The ν bound ranges over the projection of L. -/
structure Pieces (L : Subgroup (D × P)) (a : D → ℂ) (τ : P → ℂ)
    (μ : (L → ℂ) → ℂ) (ν : (D → ℂ) → ℂ) : Prop where
  /-- Sheet averaging laws hold at every seed moment order. -/
  laws : ∀ r, Laws L (seedPower a r) μ ν
  /-- The lifted average respects subtraction of the identity-sheet term. -/
  subLift : ∀ r, μ (off L a τ r) =
    μ (paired L a τ r) - μ (part L (seedPower a r) 1)
  /-- The base average respects subtraction of the restricted seed moment. -/
  subBase : ∀ r, ν (away L a r) =
    ν (seedPower a r) - ν (cut L (seedPower a r))
  /-- A uniform modulus bound on the lifted remainder controls its average. -/
  domLift : ∀ r (b : ℝ), 0 ≤ b → (∀ x : L, ‖off L a τ r x‖ ≤ b) → ‖μ (off L a τ r)‖ ≤ b
  /-- A bound on the projected base remainder controls its base average. -/
  domBase : ∀ r (b : ℝ), 0 ≤ b → (∀ x : L, ‖away L a r x.1.1‖ ≤ b) → ‖ν (away L a r)‖ ≤ b

variable {L : Subgroup (D × P)} {a : D → ℂ} {μ : (L → ℂ) → ℂ} {ν : (D → ℂ) → ℂ}
  {η : ℝ}

theorem Pieces.bound (h : Pieces L a τ μ ν) (c : Clock T q τ)
    (unit : ∀ x : L, ‖a x.1.1‖ ≤ 1) (nonneg : 0 ≤ η)
    (gap : ∀ x : L, (x.1.1, (1 : P)) ∉ L → ‖a x.1.1‖ ≤ η) (r : ℕ) :
    ‖μ (paired L a τ r) - ν (seedPower a r) / (Nat.card (vertical L) : ℂ)‖ ≤
      (1 / 2 : ℝ) ^ r + η ^ r / (Nat.card (vertical L) : ℝ) := by
  obtain ⟨atOne, small⟩ := c.bound
  have half : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have ho : ‖μ (off L a τ r)‖ ≤ (1 / 2 : ℝ) ^ r := by
    apply h.domLift r _ (pow_nonneg half r)
    intro x
    by_cases hx : x.1.2 = 1
    · unfold off paired part seedPower
      rw [ite_eq_left hx, hx, atOne, mul_one, sub_self, norm_zero]
      exact pow_nonneg half r
    · simp only [off, part, ite_eq_right hx, sub_zero, paired, Complex.norm_pow, Complex.norm_mul]
      apply pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_right (unit x) (norm_nonneg _)).trans
        ((one_mul _).le.trans (small _ hx))
  have ha : ‖ν (away L a r)‖ ≤ η ^ r := by
    apply h.domBase r _ (pow_nonneg nonneg r)
    intro x
    by_cases hx : (x.1.1, (1 : P)) ∈ L
    · unfold away cut
      rw [ite_eq_left hx, sub_self, norm_zero]
      exact pow_nonneg nonneg r
    · simp only [away, cut, ite_eq_right hx, sub_zero, seedPower, Complex.norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (gap x hx) r
  have nk : (Nat.card (vertical L) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt Nat.card_pos)
  have localMass : ν (cut L (seedPower a r)) / (Nat.card (vertical L) : ℂ) =
      μ (part L (seedPower a r) 1) :=
    (div_eq_iff nk).mpr (((h.laws r).local_weight _ (Or.inl rfl)).trans (mul_comm _ _))
  have cancel : μ (paired L a τ r) - ν (seedPower a r) / (Nat.card (vertical L) : ℂ) =
      μ (off L a τ r) - ν (away L a r) / (Nat.card (vertical L) : ℂ) := by
    rw [h.subLift, h.subBase, sub_div, localMass]
    ring
  rw [cancel]
  refine (norm_sub_le _ _).trans (add_le_add ho ?_)
  rw [norm_div, Complex.norm_natCast]
  exact div_le_div_of_nonneg_right ha (Nat.cast_nonneg _)

theorem Pieces.negligible (h : Pieces L a τ μ ν) (c : Clock T q τ)
    (unit : ∀ x : L, ‖a x.1.1‖ ≤ 1) (nonneg : 0 ≤ η) (strict : η < 1)
    (gap : ∀ x : L, (x.1.1, (1 : P)) ∉ L → ‖a x.1.1‖ ≤ η) (d : ℕ) :
    Tendsto (fun r : ℕ => (r : ℝ) ^ ((d : ℝ) / 2) *
      ‖μ (paired L a τ r) - ν (seedPower a r) / (Nat.card (vertical L) : ℂ)‖)
      atTop (𝓝 0) := by
  have hi : Tendsto (fun r : ℕ => (r : ℝ) ^ d *
      ((1 / 2 : ℝ) ^ r + η ^ r / (Nat.card (vertical L) : ℝ))) atTop (𝓝 0) := by
    have first := tendsto_pow_const_mul_const_pow_of_lt_one d
      (show 0 ≤ (1 / 2 : ℝ) by norm_num) (by norm_num)
    have second := tendsto_pow_const_mul_const_pow_of_lt_one d nonneg strict
    simpa only [Nat.cast_pow, mul_add, mul_div_assoc, zero_div, add_zero] using
      first.add (second.div_const (Nat.card (vertical L) : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
    (Eventually.of_forall (fun r => mul_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (norm_nonneg _))) ?_
  apply (eventually_ge_atTop (1 : ℕ)).mono
  intro r hr
  have le : (r : ℝ) ^ ((d : ℝ) / 2) ≤ (r : ℝ) ^ d := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr)
      (by linarith [show 0 ≤ (d : ℝ) from Nat.cast_nonneg _])
  exact mul_le_mul le (h.bound c unit nonneg gap r) (norm_nonneg _)
    (pow_nonneg (Nat.cast_nonneg _) _)

end Butson.SheetMeasure
end
