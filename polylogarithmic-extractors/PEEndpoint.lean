module

public import PEFinalShearParseval

public section
noncomputable section

/-! # Counting only the nonzero output characters -/

section

namespace PolylogExtractors.Shear
open Finset

variable {n p k : ℕ} {μ : Word n → ℝ}

/-- Signed difference between output mass at z and the uniform mass 2^−p. -/
@[expose] def errorAt (μ : Word n → ℝ) (f : Word n → Word p) (z : Word p) : ℝ :=
  marginalLaw μ f z - 1/2^p

theorem trivial_bias (h : Source μ k) (f : Word n → Word p) :
    bias (errorAt μ f) 0 = 0 := by
  have ht : ∑ z, marginalLaw μ f z = 1 := by
    simpa only [mul_one,h.2.1] using (Compression.moved μ f (fun _ => 1)).symm
  have hz (z : Word p) : phase 0 z = 1 := by simp [phase,sign]
  simp only [bias,hz,mul_one,errorAt,sum_sub_distrib,ht,sum_const,card_univ,
    nsmul_eq_mul,TV.card_real]
  rw [mul_div_cancel₀ _ (by positivity),sub_self]

theorem nontrivial_bias (μ : Word n → ℝ) (f : Word n → Word p)
    {a : Word p} (ha : a ≠ 0) :
    bias (errorAt μ f) a = ∑ x, μ x * phase a (f x) := by
  simp only [bias, errorAt, sub_mul, sum_sub_distrib, ← mul_sum,
    uniform_orth ha, mul_zero, sub_zero]
  exact (Compression.moved μ f (phase a)).symm

theorem energy_output (h : Source μ k) (f : Word n → Word p) :
    (2:ℝ)^p * ∑ z, errorAt μ f z ^ 2 =
      ∑ a ∈ univ.erase (0 : Word p), (∑ x, μ x * phase a (f x))^2 := by
  rw [← parseval, ← sum_erase_add _ _ (mem_univ (0 : Word p)), trivial_bias h,
    zero_pow (by decide : 2 ≠ 0),add_zero]
  exact sum_congr rfl fun a ha => congrArg (· ^ 2) (nontrivial_bias μ f (mem_erase.mp ha).1)

end PolylogExtractors.Shear

end

/-! ## The retained-seed distance in terms of character biases -/

section

namespace PolylogExtractors.Shear
open Finset

theorem distance_sq {n p s k : ℕ} {μ : Word n → ℝ} (h : Source μ k)
    (E : Word s → Word n → Word p) :
    (2 * distance (fair s) μ (fun _ _ => 1) (fun r _ => r) E)^2 ≤
      avg (fun r => ∑ a ∈ univ.erase (0 : Word p), (∑ x, μ x * phase a (E r x))^2) := by
  have nn (r : Word s) : 0 ≤ fair s r := by unfold fair; positivity
  have dist : 2 * distance (fair s) μ (fun _ _ => 1) (fun r _ => r) E =
      avg (fun r => ∑ z, |errorAt μ (E r) z|) := by
    change 2 * ((∑ r, ∑ z, |TV.gap (fair s) μ (fun _ _ => 1) (fun r _ => r) E r z|)/2) = _
    rw [mul_div_cancel₀ _ (by norm_num)]
    simp only [Compression.gap h, abs_mul, abs_of_nonneg (nn _), ← mul_sum, Bit.fair_avg, errorAt]
  rw [dist]
  refine (Avg.square _).trans (Avg.mono fun r => ?_)
  rw [← energy_output h]
  simpa only [one_mul, sq_abs, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one,
    TV.card_real] using
    sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun z => |errorAt μ (E r) z|)

end PolylogExtractors.Shear

end

/-! ## Averaging the input energy over a family of graphs -/

section

namespace PolylogExtractors.Shear
open Finset

open Classical
variable {N p e : ℕ}

private theorem fiber_bound (g : Word e → Word e) (h : ∀ c,
    (univ.filter (fun τ => g τ = c)).card ≤ p+1)
    (f : Word e → ℝ) (hf : ∀ c, 0 ≤ f c) :
    (∑ τ, f (g τ)) ≤ ((p+1:ℕ):ℝ) * ∑ c, f c := by
  rw [← sum_fiberwise univ g, mul_sum]
  refine sum_le_sum fun c _ => ?_
  calc
    _ = ∑ _τ ∈ univ.filter (fun τ => g τ = c), f c :=
      sum_congr rfl fun τ hτ => congrArg f (mem_filter.mp hτ).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h c)) (hf c)

private theorem grid_bound (G : Word p × Word e → Word N) (hG : Function.Injective G)
    (f : Word N → ℝ) (hf : ∀ u, 0 ≤ f u) :
    (∑ a ∈ univ.erase (0:Word p), ∑ c, f (G (a,c))) ≤ ∑ u, f u := by
  calc
    _ ≤ ∑ a, ∑ c, f (G (a,c)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sum_nonneg fun _ _ => hf _)
    _ = ∑ v, f (G v) := (Fintype.sum_prod_type (fun v => f (G v))).symm
    _ = ∑ u ∈ univ.image G, f u := (sum_image hG.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hf _)

theorem mean_bias {k : ℕ} {μ : Word N → ℝ} (h : Source μ k)
    (G : Word p × Word e → Word N) (hG : Function.Injective G)
    (m : Word e → Word p → Word e)
    (hc : ∀ a, a ≠ 0 → ∀ c, (univ.filter (fun τ => m τ a = c)).card ≤ p+1) :
    avg (fun τ => ∑ a ∈ univ.erase (0 : Word p), (bias μ (G (a,m τ a)))^2) ≤
      (((p+1:ℕ):ℝ) * ((2:ℝ)^N * (1/2^k))) / 2^e := by
  rw [avg, TV.card_real, sum_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ a ∈ univ.erase (0:Word p), ((p+1:ℕ):ℝ) * ∑ c, (bias μ (G (a,c)))^2 :=
      sum_le_sum fun a ha => fiber_bound (fun τ => m τ a) (hc a (mem_erase.mp ha).1)
        (fun c => (bias μ (G (a,c)))^2) (fun _ => sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((grid_bound G hG (fun u => (bias μ u)^2) (fun _ => sq_nonneg _)).trans (energy_cap h))
        (Nat.cast_nonneg _)

end PolylogExtractors.Shear

end

/-! ## A fixed nonzero character has few seeds for each second component -/

section

namespace PolylogExtractors.Shear
open Tower Finset

open Polynomial
open Classical
variable {p : ℕ}

theorem mask_value (j : ℕ) (τ : Word (deg j)) (a : Word p) :
    mask j τ a = bits j (point a ((bits j).symm τ) * (bits j).symm τ) := by
  simp only [mask,power,point,sum_mul,smul_mul_assoc,map_sum,map_smul,pow_succ]

private theorem nonconstant (j : ℕ) {a : Word p} (ha : a ≠ 0) (c : K j) :
    data j a * X - C c ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  apply ha
  funext i
  apply (algebraMap (ZMod 2) (K j)).injective
  rw [← data_coeff, ← coeff_mul_X, h]
  simp

theorem mask_count (j : ℕ) {a : Word p} (ha : a ≠ 0) (c : Word (deg j)) :
    (univ.filter (fun τ => mask j τ a = c)).card ≤ p+1 := by
  let f := data j a * X - C ((bits j).symm c)
  have hf : f ≠ 0 := nonconstant j ha _
  have hdeg : f.natDegree ≤ p+1 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (Nat.add_le_add (data_small _ _) (by simp))
    · simp
  let T := univ.filter fun τ => mask j τ a = c
  have hcard : (T.image (bits j).symm).card = T.card :=
    card_image_of_injective _ (bits j).symm.injective
  change T.card ≤ _
  rw [← hcard]
  refine le_trans (card_le_degree_of_subset_roots (p := f) ?_) hdeg
  intro t ht
  obtain ⟨τ,hτ,rfl⟩ := mem_image.mp ht
  rw [mem_roots hf,IsRoot.def]
  have e := (mem_filter.mp hτ).2
  rw [mask_value] at e
  unfold f
  rw [eval_sub, eval_mul, eval_X, eval_C, data_eval, sub_eq_zero]
  exact (bits j).eq_symm_apply.mpr e

end PolylogExtractors.Shear

end

/-! ## The shear preserves the seed in the comparison law -/

section

namespace PolylogExtractors.Shear
open Tower Finset

open Classical

theorem bound (L p r k : ℕ) {μ : Word (p+r+width L) → ℝ} (h : Source μ k) :
    (2 * distance (fair (width L)) μ (fun _ _ => 1) (fun τ _ => τ)
        (R L (p+r+width L) p))^2 ≤
      (((p+1:ℕ):ℝ) * ((2:ℝ)^(p+r+width L) * (1/2^k))) / 2^(width L) := by
  refine (distance_sq h (R L (p+r+width L) p)).trans ?_
  simp_rw [pull]
  exact mean_bias h (gather p r (width L)) (gather_inj _ _ _) (mask (index L))
    (fun _ ha => mask_count _ ha)

end PolylogExtractors.Shear

end

/-! ## The arithmetic of the discarded suffix -/

section

namespace PolylogExtractors.Shear
open Tower Finset

theorem accuracy {L N p u : ℕ} (hs : scale N ≤ L) (hu : u ≤ L) (hp : p + width L ≤ N) :
    (((p+1:ℕ):ℝ) * ((2:ℝ)^N * (1/2^(N-u-20*L)))) / 2^(width L) ≤
      (1/(2:ℝ)^(20*L))^2 := by
  have hg := width_ge L
  unfold scale at hs
  have ha : p+1 ≤ 2^L := by
    have hN := Nat.le_pow_clog (by decide : 1 < 2) (2*N)
    exact (le_trans (by omega) hN).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hpp : ((p+1:ℕ):ℝ) ≤ 2^L := by exact_mod_cast ha
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpp (by positivity))
    (by positivity)).trans ?_
  rw [← mul_div_assoc, mul_one, ← mul_div_assoc, div_div, one_div_pow,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_mul,
    ← pow_add, ← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end PolylogExtractors.Shear

end

/-! ## Strong extraction by the linear shear at high entropy -/

section

namespace PolylogExtractors.Shear
open Finset

/-- §9.3. A single polynomial shear works at every truncation length. -/
theorem strong {L N p u : ℕ} (hs : scale N ≤ L) (hu : u ≤ L) (hp : p+width L ≤ N) :
    Strong (R L N p) (N-u-20*L) (20*L) := by
  refine ⟨R_add L N p, ?_⟩
  obtain ⟨r,hr⟩ : ∃ r, N = p+r+width L := ⟨N-(p+width L), by omega⟩
  subst N
  intro μ hμ
  have he := (bound L p r _ hμ).trans (accuracy hs hu hp)
  have h := le_of_sq_le_sq he (by positivity)
  linarith only [h, show (0:ℝ) ≤ 1 / 2^(20*L) by positivity]

end PolylogExtractors.Shear

end

/-! ## Completing each long read by the polynomial shear -/

section

namespace PolylogExtractors.JointCells.Admit
open Layout

variable {A : ℕ} {a : Kit A} {p : CellCase} (h : Admit a p)

theorem permit (t : ℕ) (l : p.n ≤ t) (r : t ≤ p.n+p.n) :
    ReadPermit p t (d p) (g p a.C) (a.G (h.seed t l r)) := by
  have e := big p
  have f := h.space.base
  have b : 2*L p ≤ d p := by omega
  exact ⟨a.law (h.seed t l r),h.space.reserve,b,by omega,h.space.available,h.space.four⟩

/-- Apply the final polynomial shear to the intermediate read selected by label c. -/
@[expose] def readTail (k l : ℕ) (x : p.small ≤ k) (y : k ≤ p.n)
    (τ : Word (last p)) (c : Word (g p a.C)) (w : Word p.n) : Word (tail p a.C k l) :=
  Shear.R (L p) (N p a.C k) (tail p a.C k l) τ (h.middle k x y c w)

theorem tail_add (k l : ℕ) (x : p.small ≤ k) (y : k ≤ p.n)
    (τ : Word (last p)) (c : Word (g p a.C)) (v w : Word p.n) :
    h.readTail k l x y τ c (v+w) = h.readTail k l x y τ c v + h.readTail k l x y τ c w := by
  simp only [readTail,(h.long_ok k x y).1,Shear.R_add]

theorem short_on {k : ℕ} (X : Word k ↪ Word p.n) :
    uniformError (fun σ x => h.label σ (X x)) (p.small/4) (20*L p) :=
  Lengths.restrict X X.injective (E := h.label) h.short_ok.2

theorem side (k l : ℕ) (x : p.small ≤ k) (y : k ≤ p.n)
    (b : 200*L p+last p ≤ l) (X : Word k ↪ Word p.n) :
    (restrict h.label (h.readTail k l x y) X).Good p.u (20*L p) := by
  have t := h.space.base
  have c := h.space.read_room x
  have u := Shear.strong (L := L p) (N := N p a.C k) (p := tail p a.C k l)
    (u := p.u) (h.space.scale_N y) (by omega) (h.space.shear_room x b)
  have v := Lengths.restrict X X.injective (E := h.middle k x y) (h.long_ok k x y).2
  exact Side.ready (h.short_on X) c.1 v c.2.2.1 u.2 le_rfl

end PolylogExtractors.JointCells.Admit

end

/-! ## Instantiate the pair and sum maps on the common domain -/

section

namespace PolylogExtractors.JointCells.Admit
open Layout

variable {A : ℕ} {a : Kit A} {p : CellCase} (h : Admit a p)

/-- A `PairBox` with a joint seed, two labels and a tail from each input. -/
@[expose] def pair : PairBox p where
  s := early p
  e := last p
  g := g p a.C
  a := tail p a.C p.k₁ (first p)
  b := tail p a.C p.k₂ (second p)
  G := a.G (h.seed (p.n+p.n) (Nat.le_add_right _ _) le_rfl)
  L := h.label
  R := h.readTail p.k₁ (first p) (min_le_left _ _) h.space.x
  S := h.readTail p.k₂ (second p) (min_le_right _ _) h.space.y
  len := h.space.lengths.1
  pay := h.permit (p.n+p.n) (Nat.le_add_right _ _) le_rfl
  first := h.side _ _ (min_le_left _ _) h.space.x (halves p h.space.four).1
  second := h.side _ _ (min_le_right _ _) h.space.y (halves p h.space.four).2.1

/-- A `SumBox` with labels additive at each fixed seed and a tail additive at each fixed seed and
label. -/
@[expose] def sum : SumBox p where
  s := early p
  e := last p
  g := g p a.C
  a := tail p a.C p.k₁ (Layout.loss p)
  G := a.G (h.seed p.n le_rfl (Nat.le_add_right _ _))
  L := h.label
  R := h.readTail p.k₁ (Layout.loss p) (min_le_left _ _) h.space.x
  len := h.space.lengths.2
  pay := h.permit p.n le_rfl (Nat.le_add_right _ _)
  first := h.side p.k₁ (Layout.loss p) (min_le_left _ _) h.space.x
    ((halves p h.space.four).2.1.trans (halves p h.space.four).2.2.1)
  second := fun Y => h.short_on Y
  addL := h.short_ok.1
  addR := h.tail_add p.k₁ (Layout.loss p) (min_le_left _ _) h.space.x

/-- Select the constructed pair or sum extractor according to the input mode. -/
@[expose] def output : (m : Mode) → Output p m
  | .pair => h.pair.run
  | .sum => h.sum.run

end PolylogExtractors.JointCells.Admit

end

/-! ## Equality and addition for concatenated words -/

section

open Classical

namespace PolylogExtractors

namespace Net

open Finset Tower

variable {n k j L T : ℕ}

theorem joined {a b : ℕ} {x y : Word a} {u v : Word b} (e : Fin.append x u = Fin.append y v) :
    x = y ∧ u = v := by
  constructor
  · funext i
    simpa only [Fin.append_left] using congrFun e (i.castAdd b)
  · funext i
    simpa only [Fin.append_right] using congrFun e (i.natAdd a)

theorem plus {a b : ℕ} (x y : Word a) (u v : Word b) :
    Fin.append (x+y) (u+v) = Fin.append x u + Fin.append y v := by
  funext i
  cases i using Fin.addCases <;> simp [Fin.append_left,Fin.append_right]

end Net
end PolylogExtractors

end
