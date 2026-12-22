module

public import PEStoryPrices
public import WMultiBase
import ADResults
import PEResolution
import PESurplusGeneral
import WMultiRank

public section
noncomputable section

/-! # The projected label and the surplus on one power -/

section

open Finset
namespace PolylogExtractors.Lift.Solo

open Two

/-- Coefficient converting the repetition bound into the required entropy surplus for one
projection. -/
@[expose] def cost (A : ℝ) : ℝ := 2 * 4096 * 15^2 * 256 * 3 * A

theorem room {p h m : ℕ} {A D L α : ℝ}
    (hp : (p:ℝ)*α ≤ A * Real.logb 2 (2*m/L)) (hα : 0 < α) (hh : 1 ≤ h)
    (hm : cost A*h*D^2/α * Real.logb 2 (2*m/L) ≤ L) :
    (m:ℝ) + 4096 * (15*D)^2 * (↑(256*(p*(h+2)) : ℕ) : ℝ) ≤ L + (m-L/2) := by
  have hi : (h:ℝ)+2 ≤ 3*h := by
    have hi : (1:ℝ) ≤ h := by exact_mod_cast hh
    linarith
  have work := mul_le_mul_of_nonneg_left
    (mul_le_mul hp hi (by positivity : (0:ℝ) ≤ h+2) ((show 0 ≤ (p:ℝ)*α by positivity).trans hp))
    (show (0:ℝ) ≤ 2*4096*15^2*256*D^2 by positivity)
  rw [div_mul_eq_mul_div] at hm
  have bound : 2*4096*15^2*256*D^2*((p:ℝ)*α*(h+2)) ≤ L*α := by
    refine work.trans ?_
    convert (div_le_iff₀ hα).mp hm using 1
    unfold cost
    ring
  push_cast
  apply le_of_mul_le_mul_right _ hα
  linarith only [bound]

theorem apply_surplus {X Y : Type} [Fintype X] [Fintype Y] {m e : ℕ}
    {D L : ℝ} {μ : X → ℝ} {ν : Y → ℝ} {a : X → Word m} {b : Y → Word m}
    {F : X → Y → ℝ} (he : 1 ≤ e) (hD : 1 ≤ D)
    (hm : (m:ℝ) + 4096 * D^2 * (↑(256*e : ℕ) : ℝ) ≤ L + (m-L/2))
    (hμ : Source μ 0) (hν : Source ν 0)
    (ha : ∀ z, marginalLaw μ a z ≤ 1/(2:ℝ)^L)
    (hb : ∀ z, marginalLaw ν b z ≤ 1/(2:ℝ)^((m:ℝ)-L/2))
    (hf : ∀ x y, |F x y| ≤ 1) (h : WalshApproximation μ ν F D e) :
    score μ ν a b F ≤ 1/(2:ℝ)^e := by
  obtain ⟨B,hr,err⟩ := h (256*e) (Nat.cast_le.mpr (by omega))
  have hbnd := surplus_general
    (show (256:ℝ) ≤ ↑(256*e : ℕ) by exact_mod_cast (show 256 ≤ 256*e by omega))
    hD hm hμ hν ha hb hf hr (by rw [Real.rpow_natCast]; exact err)
  refine hbnd.trans (one_div_le_one_div_of_le (by positivity) ?_)
  rw [← Real.rpow_natCast (2:ℝ) e]
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  push_cast
  linarith [(Nat.cast_nonneg (α := ℝ) e)]

end PolylogExtractors.Lift.Solo

end

/-! ## Controlling a fractional loss in a sum of spread labels -/

section

open Classical

namespace PolylogExtractors.Flat

open Finset ApproximateDuality

/-- The repetition count is set by the reciprocal loss fraction N,
    independently of the actual dimension m. -/
theorem fractional : ∃ C : ℝ, 0 < C ∧
    ∀ (N m p : ℕ) (α : ℝ), 1 ≤ N → 0 < α → α ≤ 1 →
      C * Real.logb 2 (2*N:ℝ) / α ≤ p →
    1 ≤ p ∧ ∀ (X : Type) (_ : Fintype X) (μ : X → ℝ) (a : X → Word m),
      Source μ 0 → Spread μ a α → WalshRank.SumBound p μ a ((2:ℝ)^((m:ℝ)/N)) := by
  obtain ⟨A, hA, ha⟩ := repetition_holds
  have := bits_nonneg hA
  refine ⟨(bits A + 1) * (2:ℝ)^A, by positivity, ?_⟩
  intro N m p α hN hα hα' ht
  obtain ⟨hp, herr⟩ := repetitions hA hα hN le_rfl ht
  refine ⟨hp, ?_⟩
  intro X _ μ a hμ hs
  let d : Law X := ⟨μ, hμ.1, hμ.2.1⟩
  have h2 : ∀ u : Word m, 2 • u = 0 := by
    intro u
    rw [two_smul]
    funext i
    exact (show ∀ x : ZMod 2, x+x=0 by decide) (u i)
  have h₁ : 1 ≤ α⁻¹ := (one_le_inv₀ hα).mpr hα'
  obtain ⟨B, hB⟩ := (ha 2 1 p le_rfl le_rfl hp (Word m) h2
    (fun _ => Law.map d a) α⁻¹ h₁).1
  norm_num only [Fin.sum_univ_one, Nat.cast_ofNat] at hB
  have hcost := cost_le d a hα hs B

  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h₀ : 0 ≤ 1 - A * (2:ℝ)^(-(p:ℝ) / ((2:ℝ)^A * α⁻¹)) :=
    sub_nonneg.mpr (herr.trans (one_div_le_one_div_of_le one_pos hn |>.trans (by norm_num)))
  intro z
  refine (repeated d a p z).le.trans ((hB z).trans ?_)
  rw [show (2:ℝ)^m = (2:ℝ)^(m:ℝ) by rw [Real.rpow_natCast],
    ← Real.rpow_sub (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hl := mul_le_mul_of_nonneg_left hcost h₀
  have hmn := mul_le_mul_of_nonneg_right herr (Nat.cast_nonneg (α := ℝ) m)
  rw [div_mul_eq_mul_div, one_mul] at hmn
  linarith

end PolylogExtractors.Flat

end

/-! ## One-sided amplification up to the available entropy surplus -/

section

namespace PolylogExtractors.Lift.Solo

private theorem log_size {x : ℝ} (hx : 2 ≤ x) :
    1 ≤ Real.logb 2 x ∧ Real.logb 2 (2*(⌈x⌉₊:ℝ)) ≤ 3 * Real.logb 2 x := by
  have px : 0 < x := by linarith
  have g : 1 ≤ Real.logb 2 x := by
    rw [Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) px, Real.rpow_one]
    exact hx
  refine ⟨g, ?_⟩
  have H := Nat.ceil_lt_add_one px.le
  have h : 2*(⌈x⌉₊:ℝ) ≤ 2^2 * x := by linarith
  calc
    _ ≤ Real.logb 2 (2^2 * x) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity) h
    _ = 2 + Real.logb 2 x := by
      rw [Real.logb_mul (by norm_num) px.ne', Real.logb_pow]
      rw [Real.logb_self_eq_one (by norm_num)]
      norm_num
    _ ≤ _ := by linarith only [g]

/-- The number of copies pays a logarithm of the ratio of the
ambient dimension to the entropy on the side that is not repeated. -/
theorem repeat_one : ∃ A : ℝ, 1 ≤ A ∧
    ∀ (m : ℕ) (L α : ℝ), 0 < L → L ≤ m → 0 < α → α ≤ 1 →
    ∃ p : ℕ, 1 ≤ p ∧ Even p ∧ (p:ℝ)*α ≤ A * Real.logb 2 (2*m/L) ∧
      ∀ {X : Type} [Fintype X] {μ : X → ℝ} {a : X → Word m},
        Source μ 0 → Spread μ a α →
        ∀ z : Word m, marginalLaw (fun x : Fin p → X => ∏ i, μ (x i))
          (fun x => ∑ i, a (x i)) z ≤ 1/(2:ℝ)^((m:ℝ)-L/2) := by
  obtain ⟨C, hc, H⟩ := Flat.fractional
  refine ⟨2*(3*C+2), by linarith, ?_⟩
  intro m L α hL hLm hα hu
  let x := 2*(m:ℝ)/L
  have hx : 2 ≤ x := (le_div_iff₀ hL).mpr (by linarith)
  have px : 0 < x := by linarith
  let N := ⌈x⌉₊
  have hn : x ≤ (N:ℝ) := Nat.le_ceil _
  have hN : 1 ≤ N := Nat.ceil_pos.mpr px
  have hlog : 0 < Real.logb 2 (2*(N:ℝ)) :=
    Real.logb_pos (by norm_num) (by linarith)
  let t := C * Real.logb 2 (2*(N:ℝ))
  have ht : 0 < t := mul_pos hc hlog
  let p := 2 * (⌈t/α⌉₊+1)
  have hp : t/α ≤ (p:ℝ) := (Nat.le_ceil _).trans
    (Nat.cast_le.mpr (by unfold p; omega))
  refine ⟨p, by unfold p; omega, even_two.mul_right _, ?_, ?_⟩
  · have hi := Nat.ceil_lt_add_one (show 0 ≤ t/α by positivity)
    have hmul := mul_le_mul_of_nonneg_right hi.le hα.le
    rw [add_mul, div_mul_cancel₀ _ hα.ne', one_mul] at hmul
    have hi' : t ≤ C * (3 * Real.logb 2 x) :=
      mul_le_mul_of_nonneg_left (log_size hx).2 hc.le
    change (p:ℝ)*α ≤ _ * Real.logb 2 x
    unfold p
    push_cast
    linarith only [hmul, hi', (log_size hx).1, hu]
  · intro X _ μ a hμ hs z
    have hX := (H N m p α hN hα hu hp).2 X _ μ a hμ hs z
    have e : marginalLaw (fun x : Fin p → X => ∏ i, μ (x i))
        (fun x => ∑ i, a (x i)) z ≤ (2:ℝ)^((m:ℝ)/N)/2^m := by
      refine le_trans ?_ hX
      refine le_of_eq (Finset.sum_congr rfl fun x _ => ?_)
      by_cases hy : ∑ i, a (x i) = z <;> simp only [hy, ite_true, ite_false]
    have loss : (m:ℝ)/N ≤ L/2 := by
      apply (div_le_iff₀ (show (0:ℝ) < N by exact_mod_cast hN)).mpr
      linarith only [(div_le_iff₀ hL).mp hn]
    refine e.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      ← Real.rpow_add (by norm_num : 0 < (2:ℝ)), ← Real.rpow_natCast (2:ℝ) m]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith only [loss])

end PolylogExtractors.Lift.Solo

end

/-! ## Losses at the two successive restrictions -/

section

open Finset
namespace PolylogExtractors.Lift.Two

variable {X Y : Type} [Fintype X] [Fintype Y] {m p : ℕ} {D s : ℝ}
  {μ : X → ℝ} {ν : Y → ℝ} {a : X → Word m} {b : Y → Word m} {F : X → Y → ℝ}

theorem delete {G : X → Bool} {δ : ℝ} (hμ : Source μ 0) (hν : Source ν 0)
    (hf : ∀ x y, |F x y| ≤ 1) (hl : (∑ x, if G x then 0 else μ x) ≤ δ) :
    score μ ν a b F ≤ δ + score μ ν a b (kept G F) := by
  let u (x : X) := ∑ y, μ x * ν y * F x y * phase (a x) (b y)
  let v (x : X) := ∑ y, μ x * ν y * kept G F x y * phase (a x) (b y)
  change |∑ x, u x| ≤ δ + |∑ x, v x|
  rw [← sub_le_iff_le_add]
  refine (abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ hl
  apply sum_le_sum
  intro x _
  cases hx : G x
  · simp only [v, kept, hx, Bool.false_eq_true, ite_false, mul_zero,
      zero_mul,sum_const_zero,sub_zero]
    have h : (∑ y, μ x * ν y) = μ x := by rw [← mul_sum, hν.2.1, mul_one]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans h.le)
    intro y _
    rw [abs_mul, Fourier.abs_phase, mul_one, abs_mul, abs_of_nonneg (mul_nonneg (hμ.1 x) (hν.1 y))]
    exact mul_le_of_le_one_right (mul_nonneg (hμ.1 x) (hν.1 y)) (hf x y)
  · simp [u,v,kept,hx]

/-- Undo Jensen with one unpowered cost for discarded rows. -/
theorem reverse {G : X → Bool} {ε δ : ℝ} (hp : 1 ≤ p) (he : Even p)
    (hμ : Source μ 0) (hν : Source ν 0) (hf : ∀ x y, |F x y| ≤ 1)
    (hl : (∑ x, if G x then 0 else μ x) ≤ δ)
    (hn : 0 ≤ ε)
    (h : score μ (many p ν) a (label p b) (table p G F) ≤ ε^p) :
    score μ ν a b F ≤ δ + ε :=
  (delete hμ hν hf hl).trans (add_le_add_right
    (le_of_pow_le_pow_left₀ (by omega : p ≠ 0) hn ((jensen (ν := ν) hp he hμ).trans h)) δ)

end PolylogExtractors.Lift.Two

end

/-! ## A common set of rows for all requested precisions -/

section

open Classical Finset WalshRank.Product

namespace PolylogExtractors.Lift.Truncate

/-- Scale the error on each row by its allowed conditional error. One
witness per excluded row suffices for a finite union bound over levels. -/
theorem filter_rows {X : Type} [Fintype X] {μ : X → ℝ} {a : ℕ}
    (hμ : Source μ 0) (ha : 1 ≤ a)
    (E : ℕ → X → ℝ) (hn : ∀ j x, 0 ≤ E j x)
    (he : ∀ j, (∑ x, μ x * E j x) ≤ 1 / (2 : ℝ) ^ (6 * (a+j))) :
    ∃ G : X → Bool, (∑ x, if G x then 0 else μ x) ≤ 1 / (2 : ℝ) ^ a ∧
      ∀ x, G x → ∀ j, E j x ≤ 1 / (2 : ℝ) ^ (4 * (a+j)) := by
  let good (x : X) := ∀ j, E j x ≤ 1 / (2 : ℝ) ^ (4 * (a+j))
  have witness (x : X) : ∃ j, ¬ good x → 1 / (2 : ℝ) ^ (4 * (a+j)) < E j x := by
    by_cases h : good x
    · exact ⟨0, fun h' => (h' h).elim⟩
    unfold good at h
    push Not at h
    obtain ⟨j, hj⟩ := h
    exact ⟨j, fun _ => hj⟩
  choose w hw using witness
  let R := univ.sup w
  let L (j : Level R) (x : X) := μ x * E j.val x * (2 : ℝ) ^ (4 * (a+j.val))
  have nn (j : Level R) (x : X) : 0 ≤ L j x :=
    mul_nonneg (mul_nonneg (hμ.1 x) (hn _ _)) (by positivity)
  refine ⟨fun x => decide (good x), ?_, fun x hx => of_decide_eq_true hx⟩
  calc
    _ ≤ ∑ x, ∑ j : Level R, L j x := by
      refine sum_le_sum fun x _ => ?_
      by_cases h : good x
      · simp only [h, decide_true, ↓reduceIte]
        exact sum_nonneg fun j _ => nn j x
      simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      let j : Level R := ⟨w x, Nat.lt_succ_of_le (le_sup (f := w) (mem_univ x))⟩
      refine le_trans ?_ (single_le_sum (fun i _ => nn i x) (mem_univ j))
      unfold L
      rw [mul_assoc]
      exact le_mul_of_one_le_right (hμ.1 x) ((div_lt_iff₀ (by positivity)).mp (hw x h)).le
    _ = ∑ j : Level R, ∑ x, L j x := sum_comm
    _ ≤ ∑ j : Level R, 1 / (2 : ℝ) ^ (2*a) * ((2 : ℝ) ^ j.val)⁻¹ := by
      refine sum_le_sum fun j _ => ?_
      unfold L
      rw [← sum_mul]
      refine le_trans (mul_le_mul_of_nonneg_right (he j.val) (by positivity)) ?_
      rw [show 6*(a+j.val) = 2*(a+j.val) + 4*(a+j.val) by omega, pow_add,
        div_mul_eq_div_div, div_mul_cancel₀ _ (by positivity), ← div_eq_mul_inv,
          ← div_mul_eq_div_div,
        ← pow_add]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    _ ≤ 1 / (2 : ℝ) ^ (2*a) * 2 := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (level_sum R) (by positivity)
    _ ≤ 1 / (2 : ℝ) ^ a := by
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by positivity),
        one_mul, ← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) (by omega)

end PolylogExtractors.Lift.Truncate

end

/-! ## A truncated product with a common row and independent columns -/

section

open Classical Finset WalshRank.Product

namespace PolylogExtractors.Lift.Truncate

variable {X Y : Type} {p k : ℕ}

/-- The initial term has no predecessor. -/
@[expose] def diff (A : ℕ → Matrix X Y ℂ) (j : ℕ) : Matrix X Y ℂ :=
  A j - if 0 < j then A (j-1) else 0

/-- The product of differences at a single tuple of levels. -/
@[expose] def term (A : ℕ → Matrix X Y ℂ) (j : Fin p → Level k) :
    Matrix X (Fin p → Y) ℂ :=
  Matrix.of fun x y => ∏ i, diff A (j i).val x (y i)

/-- Total level at most k, before the row restriction. -/
@[expose] def cutoff (A : ℕ → Matrix X Y ℂ) (p k : ℕ) : Matrix X (Fin p → Y) ℂ :=
  ∑ j ∈ bins (Fin p) k, term A j

variable [Fintype Y]

theorem add_rank (A B : Matrix X Y ℂ) : (A + B).rank ≤ A.rank + B.rank := by
  rw [← Matrix.finrank_range_mulVecLin, ← Matrix.finrank_range_mulVecLin,
    ← Matrix.finrank_range_mulVecLin, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem sum_rank {I : Type} (s : Finset I) (A : I → Matrix X Y ℂ) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (add_rank _ _).trans (Nat.add_le_add_left ih _)

theorem factors {K : Type} [Field K] (A : Matrix X Y K) :
    ∃ (u : X → Fin A.rank → K) (v : Fin A.rank → Y → K),
      ∀ x z, A x z = ∑ k, u x k * v k z := by
  let S := Submodule.span K (Set.range A.col)
  have : Module.Finite K S := Module.Finite.span_of_finite K (Set.finite_range A.col)
  let b := Module.finBasisOfFinrankEq K S A.finrank_span_range_col
  let c (z : Y) : S := ⟨A.col z, Submodule.subset_span ⟨z, rfl⟩⟩
  refine ⟨fun x k => (b k).val x, fun k z => b.repr (c z) k, ?_⟩
  intro x z
  have h := congrArg (fun w : S => w.val x) (b.sum_repr (c z))
  simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm, c, Matrix.col_apply] using h.symm

/-- Each coordinate can use a different column basis. -/
theorem product_rank (A : Fin p → Matrix X Y ℂ) :
    (Matrix.of fun x (y : Fin p → Y) => ∏ i, A i x (y i)).rank ≤ ∏ i, (A i).rank := by
  choose u v h using fun i => factors (A i)
  let I := (i : Fin p) → Fin (A i).rank
  let U : Matrix X I ℂ := Matrix.of fun x t => ∏ i, u i x (t i)
  let V : Matrix I (Fin p → Y) ℂ := Matrix.of fun t y => ∏ i, v i (t i) (y i)
  have eq : (Matrix.of fun x (y : Fin p → Y) => ∏ i, A i x (y i)) = U * V := by
    ext x y
    rw [Matrix.of_apply, Matrix.mul_apply]
    simp_rw [h]
    rw [Fintype.prod_sum (fun i t => u i x t * v i t (y i))]
    exact sum_congr rfl fun t _ => prod_mul_distrib
  rw [eq]
  exact (Matrix.rank_mul_le_left U V).trans (by
    simpa only [I, Fintype.card_pi, Fintype.card_fin] using U.rank_le_card_width)

end PolylogExtractors.Lift.Truncate

end
