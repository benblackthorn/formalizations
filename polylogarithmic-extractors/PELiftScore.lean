module

public import PESurplusFirst
public import WRGap
public import WSign

public section
noncomputable section

/-! # The uniform Walsh game with a penalty for disagreements -/

section

open Classical

namespace PolylogExtractors.Lift

open Finset
open WalshRank (liftTable changes entries energy cosSq corr walsh Sparse cutoff)

variable {d q ℓ : ℕ}

private theorem pair_avg (f : Word d → Word d → ℝ) :
    avg (fun x => avg (f x)) = (∑ x, ∑ y, f x y) / (2 : ℝ) ^ (2 * d) := by
  have hc : Fintype.card (Word d) = 2 ^ d := WalshRank.card_word d
  simp only [avg, hc, Nat.cast_pow, Nat.cast_ofNat, ← sum_div]
  rw [div_div, ← pow_add, ← two_mul]

private theorem error_avg (M : Word d → Word d → ℝ) (B : Matrix (Word d) (Word d) ℂ) :
    avg (fun x => avg (fun y => if B x y = (M x y : ℂ) then 0 else (1 : ℝ))) =
      (changes (liftTable M) B : ℝ) / (2 : ℝ) ^ (2 * d) := by
  let bad (z : Word d × Word d) := B z.1 z.2 ≠ (M z.1 z.2 : ℂ)
  have count : (changes (liftTable M) B : ℝ) = ∑ z, if bad z then (1 : ℝ) else 0 := by
    simp only [changes, entries, Nat.card_eq_fintype_card, Fintype.card_subtype,
      sum_boole, bad, liftTable, Matrix.of_apply, ne_comm]
  rw [pair_avg, count, Fintype.sum_prod_type]
  simp only [bad, ite_not]

private theorem energy_pos {X : WalshRank.CM d} (hne : X ≠ 0) : 0 < energy X := by
  obtain ⟨x, hx⟩ := not_forall.mp (mt Matrix.ext hne)
  obtain ⟨y, hy⟩ := not_forall.mp hx
  change X x y ≠ 0 at hy
  unfold energy
  refine sum_pos' (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) ⟨x, mem_univ _, ?_⟩
  exact sum_pos' (fun _ _ => sq_nonneg _) ⟨y, mem_univ _, pow_pos (norm_pos_iff.mpr hy) 2⟩

/-- For bounded entries the energy is at most the number of pairs. -/
private theorem corr_sq_le {M : Word d → Word d → ℝ} (hm : ∀ x y, |M x y| ≤ 1)
    (hne : liftTable M ≠ 0) : corr M ^ 2 ≤ cosSq (liftTable M) := by
  have he : energy (liftTable M) ≤ (2 : ℝ) ^ (2 * d) := by
    rw [← WalshRank.sum_one_words]
    unfold energy liftTable
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    rw [Matrix.of_apply, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hm x y)
  have hs : (∑ x, ∑ y, (walsh x y : ℂ) * liftTable M x y) =
      ((∑ x, ∑ y, walsh x y * M x y : ℝ) : ℂ) := by
    simp only [liftTable, Matrix.of_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  unfold corr cosSq
  rw [hs, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, sq ((2 : ℝ) ^ (2 * d))]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (by positivity) (energy_pos hne))
    (mul_le_mul_of_nonneg_left he (by positivity))

private theorem sparse_corr (M : Word d → Word d → ℝ) (B : Matrix (Word d) (Word d) ℂ)
    (hq : 0 < q) (hd : 128 * q ≤ d) (hl : ℓ ^ 2 ≤ q * d)
    (hm : ∀ x y, |M x y| ≤ 1) (hb : B.rank ≤ 2 ^ ℓ)
    (hs : Sparse (changes (liftTable M) B) (↑(64 * q : ℕ)) d) :
    corr M ≤ 1 / (2 : ℝ) ^ (2 * q) := by
  by_cases hz : liftTable M = 0
  · have hzero (x y : Word d) : M x y = 0 :=
      Complex.ofReal_eq_zero.mp (congrArg (fun X : WalshRank.CM d => X x y) hz)
    rw [show corr M = 0 by simp [corr, hzero]]
    positivity
  have hr : (B.rank : ℝ) ≤ (2 : ℝ) ^ cutoff d (↑(64 * q : ℕ)) := by
    refine le_trans (b := (2 : ℝ) ^ ℓ) (by exact_mod_cast hb) ?_
    rw [← Real.rpow_natCast, cutoff]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    apply Real.le_sqrt_of_sq_le
    have h : (ℓ : ℝ) ^ 2 ≤ (q : ℝ) * d := by exact_mod_cast hl
    push_cast
    linarith only [h, sq_nonneg (ℓ : ℝ)]
  have ha : ((64 * q : ℕ) : ℝ) ≤ d := by exact_mod_cast (show 64 * q ≤ d by omega)
  have ho := WalshRank.Bridge.overlap d (↑(64 * q : ℕ)) (liftTable M) B
    (by positivity) ha hz hs hr
  refine le_of_sq_le_sq ((corr_sq_le hm hz).trans (ho.le.trans ?_)) (by positivity)
  rw [one_div, ← Real.rpow_natCast (2 : ℝ) (2 * q), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  have h : (1 : ℝ) ≤ q := by exact_mod_cast hq
  push_cast
  linarith only [h]

/-- Either the penalty covers the whole correlation, or the sparse overlap bound applies. -/
theorem square (M : Word d → Word d → ℝ) (B : Matrix (Word d) (Word d) ℂ)
    (hq : 0 < q) (hd : 128 * q ≤ d) (hl : ℓ ^ 2 ≤ q * d)
    (hm : ∀ x y, |M x y| ≤ 1) (hb : B.rank ≤ 2 ^ ℓ) :
    avg (fun x => avg (fun y => phase x y * M x y - (2 : ℝ) ^ (64 * q) *
      (if B x y = (M x y : ℂ) then 0 else (1 : ℝ)))) ≤ 1 / (2 : ℝ) ^ (2 * q) := by
  have hc : avg (fun x => avg (fun y => phase x y * M x y)) = corr M := by
    rw [pair_avg]
    simp only [Fourier.walsh_eq, corr]
  simp only [Avg.sub, Avg.cmul, hc, error_avg]
  by_cases hs : Sparse (changes (liftTable M) B) (↑(64 * q : ℕ)) d
  · exact (sub_le_self _ (by positivity)).trans (sparse_corr M B hq hd hl hm hb hs)
  have hu : corr M ≤ 1 := by
    rw [← hc]
    refine Avg.le fun x => Avg.le fun y => (le_abs_self _).trans ?_
    rw [abs_mul, Fourier.abs_phase, one_mul]
    exact hm x y
  refine le_trans (sub_nonpos.mpr (hu.trans ?_)) (by positivity)
  rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul, mul_comm ((2 : ℝ) ^ (64 * q))]
  rw [Sparse, Real.rpow_natCast] at hs
  exact (not_le.mp hs).le

end PolylogExtractors.Lift

end

/-! ## The Walsh bound for signed submatrices -/

section

open Classical

namespace PolylogExtractors.Lift

/-- Rows and columns may repeat. The two signs preserve entrywise agreement. -/
theorem minor {X Y : Type} [Finite Y] {d q ℓ : ℕ}
    (M : X → Y → ℝ) (B : Matrix X Y ℂ)
    (hq : 0 < q) (hd : 128 * q ≤ d) (hl : ℓ ^ 2 ≤ q * d)
    (hm : ∀ x y, |M x y| ≤ 1) (hb : B.rank ≤ 2 ^ ℓ)
    (r : Word d → X) (s : Word d → Y) (u v : Word d → ℝ)
    (hu : ∀ i, |u i| = 1) (hv : ∀ i, |v i| = 1) :
    avg (fun i => avg (fun j => phase i j * u i * v j * M (r i) (s j) -
      (2 : ℝ) ^ (64 * q) * (if B (r i) (s j) = (M (r i) (s j) : ℂ) then 0 else (1 : ℝ)))) ≤
      1 / (2 : ℝ) ^ (2 * q) := by
  let N (i j : Word d) := u i * M (r i) (s j) * v j
  let C := Matrix.diagonal (fun i => (u i : ℂ)) * B.submatrix r s *
    Matrix.diagonal (fun j => (v j : ℂ))
  have hN (i j : Word d) : |N i j| ≤ 1 := by
    simp only [N, abs_mul, hu, hv, one_mul, mul_one]
    exact hm (r i) (s j)
  have hC : C.rank ≤ 2 ^ ℓ := by
    refine (Matrix.rank_mul_le_left _ _).trans ?_
    refine (Matrix.rank_mul_le_right _ _).trans ?_
    exact (B.rank_submatrix_le r s).trans hb
  have sign_ne {a : ℝ} (ha : |a| = 1) : (a : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_pos.mp (zero_lt_one.trans_eq ha.symm))
  refine le_of_eq_of_le ?_ (square N C hq hd hl hN hC)
  refine Avg.cong fun i => Avg.cong fun j => ?_
  simp only [C, N, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.submatrix_apply,
    Complex.ofReal_mul, mul_left_inj' (sign_ne (hv j)), mul_right_inj' (sign_ne (hu i))]
  rw [mul_right_comm (phase i j * u i), mul_assoc (phase i j) (u i), mul_assoc (phase i j)]

end PolylogExtractors.Lift

end

/-! ## Coordinates along the image of the transpose -/

section

namespace PolylogExtractors.Lift

local notation "𝔽" => ZMod 2

variable {n m : ℕ}

/-- The first coordinate selects a coset of the transpose image. The second
coordinate contributes the character evaluated at the projected word. -/
theorem transpose_chart (L : Word n →ₗ[𝔽] Word m) (hL : Function.Surjective L) :
    ∃ E : Word (n - m) × Word m ≃ Word n, ∀ v u x,
      phase x (E (v, u)) = phase x (E (v, 0)) * phase (L x) u := by
  have hi : Function.Injective (Flat.transpose L) := by
    have h₁ : Function.LeftInverse Flat.coords (Flat.linear (n := m)) := Flat.coords_linear
    have h₂ : Function.LeftInverse Flat.linear (Flat.coords (n := n)) := Flat.linear_coords
    exact h₂.injective.comp ((LinearMap.dualMap_injective_of_surjective hL).comp h₁.injective)
  obtain ⟨C, hC⟩ := (LinearMap.range (Flat.transpose L)).exists_isCompl
  have hdim : Module.finrank 𝔽 (Word (n - m)) = Module.finrank 𝔽 C := by
    have h := Submodule.finrank_add_eq_of_isCompl hC.symm
    rw [LinearMap.finrank_range_of_inj hi] at h
    simpa only [Word, Module.finrank_fin_fun] using (Nat.eq_sub_of_add_eq h).symm
  let e := LinearEquiv.ofFinrankEq _ _ hdim
  let t := LinearEquiv.ofInjective (Flat.transpose L) hi
  refine ⟨((e.prodCongr t).trans (C.prodEquivOfIsCompl _ hC.symm)).toEquiv, ?_⟩
  intro v u x
  change phase x ((e v : Word n) + Flat.transpose L u) =
    phase x ((e v : Word n) + Flat.transpose L 0) * phase (L x) u
  rw [map_zero, add_zero, Fourier.sum_input, Fourier.swap x (Flat.transpose L u),
    ← Flat.transpose_eval, Fourier.swap u (L x)]

end PolylogExtractors.Lift

end

/-! ## The square Walsh bound after the last projection -/

section

open Classical

namespace PolylogExtractors.Lift

local notation "𝔽" => ZMod 2

/-- At each offset of the transpose image, the two extra phases are a row sign
and a column sign for the square Walsh matrix. -/
theorem reindex_square {X Y : Type} [Fintype Y] {n m d q ℓ : ℕ}
    (M : X → Y → ℝ) (B : Matrix X Y ℂ)
    (hq : 0 < q) (hd : 128 * q ≤ d) (hl : ℓ ^ 2 ≤ q * d)
    (hm : ∀ x y, |M x y| ≤ 1) (hb : B.rank ≤ 2 ^ ℓ)
    (a : X → Word n) (b : Y → Word n) (r : Word m → X) (s : Word d → Y)
    (u : Word d → Word m) (c : Word n) (L : Word m →ₗ[𝔽] Word d)
    (hL : Function.Surjective L) (h : ∀ j, L (u j) = j)
    (hphase : ∀ z j, phase (a (r z)) (b (s j)) = phase (a (r z)) c * phase z (u j)) :
    avg (fun j => avg (fun z => phase (a (r z)) (b (s j)) * M (r z) (s j) -
      (2 : ℝ) ^ (64 * q) * (if B (r z) (s j) = (M (r z) (s j) : ℂ) then 0 else (1 : ℝ)))) ≤
      1 / (2 : ℝ) ^ (2 * q) := by
  obtain ⟨E, hE⟩ := transpose_chart L hL
  rw [Avg.interchange, ← Avg.reindex E, Avg.product]
  refine Avg.le fun v => ?_
  refine le_of_eq_of_le ?_ (minor M B hq hd hl hm hb (fun i => r (E (v, i))) s
    (fun i => phase (a (r (E (v, i)))) c) (fun j => phase (u j) (E (v, 0)))
    (fun _ => Fourier.abs_phase _ _) (fun _ => Fourier.abs_phase _ _))
  refine Avg.cong fun i => Avg.cong fun j => ?_
  rw [hphase, Fourier.swap _ (u j), hE, h, Fourier.swap j i,
    ← mul_assoc (phase _ c), mul_comm _ (phase i j), ← mul_assoc (phase i j)]

end PolylogExtractors.Lift

end

/-! ## Choosing a maximizing representative for each word -/

section

open Classical Finset

namespace PolylogExtractors.Lift

/-- A maximum on each fiber bounds the source average up to the error
from replacing the marginal law by the uniform law. -/
theorem pull {X : Type} [Fintype X] {m D : ℕ} (μ : X → ℝ) (z : X → Word m)
    (hμ : Source μ 0) (hD : 0 < D)
    (hz : ∀ s, |marginalLaw μ z s - fair m s| ≤ 1 / (2 : ℝ)^(m+D))
    (f : X → ℝ) (K : ℝ) (hf : ∀ x, |f x| ≤ K) :
    ∃ r : Word m → X, (∀ s, z (r s) = s) ∧
      ∑ x, μ x * f x ≤ avg (fun s => f (r s)) + K / (2 : ℝ)^D := by
  let fiber (s : Word m) := univ.filter fun x => z x = s
  have mass (s : Word m) : marginalLaw μ z s = ∑ x ∈ fiber s, μ x := by
    unfold marginalLaw
    refine Eq.trans ?_ (sum_filter (s := univ) (fun x => z x = s) μ).symm
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : z x = s <;> simp [hx]
  have hpow : 0 < (2 : ℝ)^m := pow_pos zero_lt_two _
  have gap : 1 / (2 : ℝ)^(m+D) < 1 / (2 : ℝ)^m :=
    one_div_lt_one_div_of_lt hpow (pow_lt_pow_right₀ one_lt_two (Nat.lt_add_of_pos_right hD))
  have ne (s : Word m) : (fiber s).Nonempty := by
    have hs : |fair m s - marginalLaw μ z s| < fair m s := by
      rw [abs_sub_comm]
      exact (hz s).trans_lt gap
    have pos := (sub_lt_self_iff (fair m s)).mp ((le_abs_self _).trans_lt hs)
    rw [mass s] at pos
    exact nonempty_of_sum_ne_zero pos.ne'
  obtain ⟨r, hr⟩ := Classical.skolem.mp fun s => exists_max_image (fiber s) f (ne s)
  refine ⟨r, fun s => (mem_filter.mp (hr s).1).2, ?_⟩
  calc
    ∑ x, μ x * f x ≤ ∑ s, marginalLaw μ z s * f (r s) := by
      rw [← sum_fiberwise univ z]
      refine sum_le_sum fun s _ => ?_
      rw [mass s, sum_mul]
      exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ((hr s).2 x hx) (hμ.1 x)
    _ ≤ ∑ s, (fair m s * f (r s) + 1 / (2 : ℝ)^(m+D) * K) := by
      refine sum_le_sum fun s _ => sub_le_iff_le_add'.mp ?_
      rw [← sub_mul]
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_mul (hz s) (hf (r s)) (abs_nonneg _) ((abs_nonneg _).trans (hz s))
    _ = avg (fun s => f (r s)) + K / (2 : ℝ)^D := by
      have card : (Fintype.card (Word m) : ℝ) = 2^m := by simp [Word, ZMod.card]
      rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, avg, card]
      simp only [fair, ← mul_sum]
      rw [one_div_mul_eq_div, one_div_mul_eq_div, ← mul_div_assoc, pow_add,
        mul_div_mul_left _ _ hpow.ne']

end PolylogExtractors.Lift

end

/-! ## Positive-mass representatives for a linear projection -/

section

namespace PolylogExtractors.Lift

open Classical Finset
local notation "𝔽" => ZMod 2

private theorem label_source {X Y : Type} [Fintype X] [Fintype Y] {k : ℕ}
    {μ : X → ℝ} {a : X → Y} (hμ : Source μ 0)
    (ha : ∀ z, marginalLaw μ a z ≤ 1 / (2 : ℝ)^k) :
    Source (marginalLaw μ a) k := by
  refine ⟨fun _ => sum_nonneg fun x _ => ite_nonneg (hμ.1 x) le_rfl, ?_, ha⟩
  unfold marginalLaw
  rw [sum_comm]
  simp [hμ.2.1]

/-- Restricting to the support before maximizing keeps every representative
in the source, even when values of the objective tie. -/
theorem represent {X : Type} [Fintype X] {n m D : ℕ} (μ : X → ℝ) (a : X → Word n)
    (hμ : Source μ 0) (hD : 0 < D)
    (ha : ∀ z, marginalLaw μ a z ≤ 1 / (2 : ℝ)^(2*m + 2*D))
    (f : X → ℝ) (K : ℝ) (hf : ∀ x, |f x| ≤ K) :
    ∃ (L : Word n →ₗ[𝔽] Word m) (r : Word m → X), Function.Surjective L ∧
      (∀ s, L (a (r s)) = s) ∧
      ∑ x, μ x * f x ≤ avg (fun s => f (r s)) + K / (2 : ℝ)^D ∧
      (∀ s, μ (r s) ≠ 0) := by
  obtain ⟨L, hL⟩ := project (m := m) (D := D) (marginalLaw μ a) (label_source hμ ha)
  let S : Set X := {x | μ x ≠ 0}
  let p (x : S) := μ x.val
  have off (x : X) (hx : x ∉ S) : μ x = 0 := not_not.mp hx
  have hp : Source p 0 := by
    refine ⟨fun x => hμ.1 x.val, ?_, fun x => hμ.2.2 x.val⟩
    exact (sum_congr_set S μ p (fun _ _ => rfl) off).symm.trans hμ.2.1
  have same (s : Word m) :
      marginalLaw (marginalLaw μ a) L s = marginalLaw p (fun x => L (a x.val)) s := by
    simp only [marginalLaw, ite_sum_zero]
    rw [sum_comm]
    refine sum_congr_set S _ _ ?_ ?_
    · intro x hx
      rw [sum_eq_single_of_mem (a x) (mem_univ _)]
      · simp [p]
      intro z _ hz
      simp [Ne.symm hz]
    · intro x hx
      simp [off x hx]
  obtain ⟨r, hr, bound⟩ := pull p (fun x => L (a x.val)) hp hD
    (fun s => by rw [← same s]; exact hL s) (fun x => f x.val) K (fun x => hf x.val)
  refine ⟨L, fun s => (r s).val, fun s => ⟨a (r s).val, hr s⟩, hr, ?_, fun s => (r s).property⟩
  exact le_trans (sum_congr_set S (fun x => μ x * f x) (fun x => p x * f x.val)
    (fun _ _ => rfl) (fun x hx => by rw [off x hx, zero_mul])).le bound

end PolylogExtractors.Lift

end

/-! ## The bounded-error game and its one-sided correlation bound -/

section

open Classical

namespace PolylogExtractors.Lift

open Finset

variable {X Y : Type} {n : ℕ}

/-- Each disagreement costs the same amount, regardless of the entry of `B`. -/
@[expose] def score (q : ℕ) (a : X → Word n) (b : Y → Word n)
    (M : X → Y → ℝ) (B : Matrix X Y ℂ) (x : X) (y : Y) : ℝ :=
  phase (a x) (b y) * M x y -
    (2 : ℝ)^(64*q) * (if B x y = (M x y : ℂ) then 0 else (1 : ℝ))

theorem score_le {q : ℕ} {a : X → Word n} {b : Y → Word n}
    {M : X → Y → ℝ} {B : Matrix X Y ℂ} (hm : ∀ x y, |M x y| ≤ 1) (x : X) (y : Y) :
    score q a b M B x y ≤ 1 := by
  unfold score
  refine (sub_le_self _ (by split <;> positivity)).trans ((le_abs_self _).trans ?_)
  rw [abs_mul, Fourier.abs_phase, one_mul]
  exact hm x y

theorem abs_score {q : ℕ} {a : X → Word n} {b : Y → Word n}
    {M : X → Y → ℝ} {B : Matrix X Y ℂ} (hm : ∀ x y, |M x y| ≤ 1) (x : X) (y : Y) :
    |score q a b M B x y| ≤ 1 + (2 : ℝ)^(64*q) := by
  unfold score
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, Fourier.abs_phase, one_mul]
    exact hm x y
  · split
    · rw [mul_zero, abs_zero]
      positivity
    · rw [mul_one, abs_of_nonneg (by positivity)]

theorem abs_expect {X : Type} [Fintype X] {μ : X → ℝ} (hμ : Source μ 0)
    {f : X → ℝ} {K : ℝ} (hf : ∀ x, |f x| ≤ K) : |∑ x, μ x * f x| ≤ K := by
  calc
    _ ≤ ∑ x, |μ x * f x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x, μ x * K := by
      refine sum_le_sum fun x _ => ?_
      rw [abs_mul, abs_of_nonneg (hμ.1 x)]
      exact mul_le_mul_of_nonneg_left (hf x) (hμ.1 x)
    _ = K := by rw [← sum_mul, hμ.2.1, one_mul]

theorem abs_avg {X : Type} [Fintype X] [Nonempty X] {f : X → ℝ} {K : ℝ}
    (hf : ∀ x, |f x| ≤ K) : |avg f| ≤ K :=
  (Avg.abs_le f).trans (Avg.le hf)

end PolylogExtractors.Lift

end
