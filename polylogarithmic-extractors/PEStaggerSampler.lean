module

public import PEStaggerMoveBridge
import PEMaxRows
import PECone
import PEJointCellsRestore

public section
noncomputable section

/-! # Movement of nonzero real functions orthogonal to constants -/

section

namespace PolylogExtractors.Stagger.Walk
open Finset Grid
variable {a : ℕ} [NeZero a]

/-- For each nonzero mean-zero function, one of the 31 moves meets the movement bound. -/
theorem movement (ha : 2 ≤ a) {f : Cube a → ℝ} (hf : ∑ x, f x = 0)
    (he : 0 < energy f) : ∃ m, 8 / 10000 * energy f < changeSq f (movePerm a m) := by
  by_contra! h
  obtain ⟨Q, hQa, hQ⟩ := large_prime a
  let _ : NeZero Q := ⟨hQ.pos.ne'⟩
  have hm : 0 < mass (lift Q f) univ := by
    rw [lift_mass]
    exact mul_pos (pow_pos (Nat.cast_pos.mpr hQ.pos) _) (mul_pos
      (Nat.cast_pos.mpr Fintype.card_pos) he)
  have hu := good_mass_lt ha hQ hQa (lift Q f) hm
    (fun axis pos => lifted_shear f axis pos h)
  exact hu.not_ge (lower hf hQa h)

end PolylogExtractors.Stagger.Walk

end

/-! ## Applying the Fourier movement estimate to the walk -/

section

namespace PolylogExtractors.Stagger.Walk

theorem contract {a : ℕ} [NeZero a] (ha : 2 ≤ a) {f : Site a → ℝ} (hf : ∑ x, f x = 0) :
    energy (transition f) + energy f / 160000 ≤ energy f := by
  apply contract_of_move
  intro he
  obtain ⟨m,hm⟩ := movement ha hf he
  exact ⟨some m, by rw [move_agrees]; exact hm⟩

end PolylogExtractors.Stagger.Walk

end

/-! ## Repetition on the cube and restriction to a sparse set -/

section

namespace PolylogExtractors.Stagger.Walk
open Finset Grid

variable {a : ℕ} [NeZero a]

/-- One independent coin is used at each step of the walk. -/
@[expose] def mix : ℕ → (Site a → ℝ) → Site a → ℝ
  | 0, f => f
  | t+1, f => transition (mix t f)

theorem mix_mean (f : Site a → ℝ) (t : ℕ) : ∑ x, mix t f x = ∑ x, f x := by
  induction t with
  | zero => rfl
  | succ t ih => rw [mix, sum_transition, ih]

omit [NeZero a] in
theorem mix_sub (f : Site a → ℝ) (c : ℝ) (t : ℕ) :
    mix t (fun x => f x - c) = fun x => mix t f x - c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [mix, ih, transition_sub, mix]

theorem mix_le (f : Site a → ℝ) (t : ℕ) : energy (mix t f) ≤ energy f := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact (transition_le (mix t f)).trans ih

/-- Sum the dissipation inequality over the first t steps. -/
private theorem cumulative (ha : 2 ≤ a) {f : Site a → ℝ}
    (hf : ∑ x, f x = 0) (t : ℕ) :
    (160000 + (t:ℝ)) * energy (mix t f) ≤ 160000 * energy f := by
  induction t with
  | zero => simp [mix]
  | succ t ih =>
    have h := contract ha ((mix_mean f t).trans hf)
    have u := transition_le (mix t f)
    have v := mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) t)
    rw [mix, Nat.cast_succ]
    linarith only [ih, h, u, v]

theorem mix_error (ha : 2 ≤ a) (f : Site a → ℝ) {t : ℕ} (ht : 2^60 ≤ t) :
    (2:ℝ)^40 * energy (fun x => mix t f x - avg f) ≤ energy f := by
  have ez : ∑ x, (f x - avg f) = 0 := by
    have v : (Fintype.card (Site a) : ℝ) * avg f = ∑ x, f x :=
      mul_div_cancel₀ _ (Nat.cast_pos.mpr Fintype.card_pos).ne'
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, v, sub_self]
  have d := cumulative ha ez t
  rw [mix_sub, variance] at d
  have h1 : (160000:ℝ) * 2^40 ≤ 160000 + t := by
    have h2 : (2:ℝ)^60 ≤ (t:ℝ) := by exact_mod_cast ht
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1
    (energy_nonneg (fun x => mix t f x - avg f))
  have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card (Site a))) (sq_nonneg (avg f))
  linarith only [d, h2, h3]

end PolylogExtractors.Stagger.Walk

end

/-! ## The cost of increasing the weight on a sparse set -/

section

namespace PolylogExtractors.Stagger.Walk
open Finset Grid
variable {a : ℕ} [NeZero a]

/-- Energy remaining in an arbitrary sparse set after mixing. -/
theorem restricted (ha : 2 ≤ a) (f : Site a → ℝ) {t : ℕ} (ht : 2^60 ≤ t)
    (S : Finset (Site a)) (hs : 2^36 * S.card ≤ Fintype.card (Site a)) :
    (2:ℝ)^32 * ∑ x ∈ S, mix t f x ^ 2 ≤ energy f := by
  have h1 : (∑ x ∈ S, mix t f x ^ 2) ≤
      2 * energy (fun x => mix t f x - avg f) + 2 * (S.card : ℝ) * (avg f)^2 := by
    calc
      _ ≤ ∑ x ∈ S, (2*(mix t f x - avg f)^2 + 2*(avg f)^2) := by
        exact sum_le_sum fun x _ => by linarith only [sq_nonneg (mix t f x - 2*avg f)]
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
          show (S.card:ℝ)*(2*(avg f)^2) = 2*(S.card:ℝ)*(avg f)^2 by ring]
        exact add_le_add (mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _))
          (by norm_num)) le_rfl
  have h2 := mul_le_mul_of_nonneg_right
    (show (2:ℝ)^36 * S.card ≤ (Fintype.card (Site a):ℝ) by exact_mod_cast hs)
    (sq_nonneg (avg f))
  linarith only [h1, h2.trans (mean_bound f), mix_error ha f ht,
    energy_nonneg f, energy_nonneg (fun x => mix t f x - avg f)]

/-- Mixing and then weighting visits to a sparse set by `2^16` gives at most twice
    the initial energy. -/
theorem weighted (ha : 2 ≤ a) (f : Site a → ℝ) {t : ℕ} (ht : 2^60 ≤ t)
    (S : Finset (Site a)) (hs : 2^36 * S.card ≤ Fintype.card (Site a)) :
    energy (fun x => (if x ∈ S then (2:ℝ)^16 else 1) * mix t f x) ≤ 2 * energy f := by
  have b : energy (fun x => (if x ∈ S then (2:ℝ)^16 else 1) * mix t f x) ≤
      energy (mix t f) + 2^32 * ∑ x ∈ S, mix t f x ^ 2 := by
    rw [energy, energy, ← sum_ite_mem_eq S (fun x => mix t f x ^ 2), mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    split
    · rw [mul_pow, ← pow_mul]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · simp
  rw [two_mul]
  exact b.trans (add_le_add (mix_le f t) (restricted ha f ht S hs))

end PolylogExtractors.Stagger.Walk

end

/-! ## Paths parameterized by consecutive blocks of random bits -/

section

namespace PolylogExtractors.Stagger.Walk
open Finset Grid

variable {Y X : Type} {r b : ℕ}

/-- Decompose the independent block string by its first block. -/
@[expose] def splitHead (Y : Type) (r : ℕ) : (Fin (r+1) → Y) ≃ Y × (Fin r → Y) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv := by
    intro f
    funext i
    cases i using Fin.cases <;> simp
  right_inv := by intro p; simp

theorem avg_cons [Fintype Y] (f : (Fin (r+1) → Y) → ℝ) :
    avg f = avg fun y => avg fun z : Fin r → Y => f (Fin.cons y z) := by
  rw [← Avg.reindex (splitHead Y r).symm f, Avg.product]
  rfl

/-- Before step i the walk is in state path A z x i. -/
@[expose] def path (A : Y → X → X) (z : Fin r → Y) (x : X) : ℕ → X
  | 0 => x
  | i+1 => if h : i < r then A (z ⟨i,h⟩) (path A z x i) else path A z x i

theorem path_step (A : Y → X → X) (z : Fin r → Y) (x : X) (i : Fin r) :
    path A z x (i.val+1) = A (z i) (path A z x i.val) := by
  rw [path, dite_eq_left i.isLt]

theorem path_head (A : Y → X → X) (y : Y) (z : Fin r → Y) (x : X) (i : ℕ) :
    path A (Fin.cons y z : Fin (r+1) → Y) x (i+1) = path A z (A y x) i := by
  induction i with
  | zero => simp [path]
  | succ i ih =>
    conv_rhs => rw [path]
    rw [path, ih]
    by_cases hi : i < r
    · have e : (⟨i+1, Nat.succ_lt_succ hi⟩ : Fin (r+1)) = (⟨i,hi⟩ : Fin r).succ := rfl
      rw [dite_eq_left (Nat.succ_lt_succ hi), dite_eq_left hi, e, Fin.cons_succ]
    · rw [dite_eq_right (by omega), dite_eq_right hi]

/-- A five-bit coin indexes the 31 motions and the lazy step. -/
@[expose] def coin : Word 5 ≃ Coin :=
  Fintype.equivOfCardEq (by rw [coin_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]; decide)

variable {a : ℕ}

/-- Apply the cube permutation encoded by five bits. -/
@[expose] def step (z : Word 5) (x : Site a) := move a (coin z) x

theorem path_mix (f : Site a → ℝ) (r : ℕ) (x : Site a) :
    avg (fun z : Fin r → Word 5 => f (path step z x r)) = mix r f x := by
  induction r generalizing x with
  | zero => exact Avg.const (X := Fin 0 → Word 5) (f x)
  | succ r ih =>
    rw [avg_cons]
    simp_rw [path_head, ih]
    exact Avg.reindex coin (fun i => mix r f (move a i x))

/-- Advance the walk by `t` moves using consecutive five-bit blocks. -/
@[expose] def stride (t : ℕ) (z : Word (t*5)) (x : Site a) :=
  path step (Strip.unpack z) x t

theorem stride_mix (f : Site a → ℝ) (t : ℕ) (x : Site a) :
    avg (fun z => f (stride t z x)) = mix t f x :=
  (Avg.reindex (splitWords t 5) (fun z => f (path step z x t))).trans (path_mix f t x)

end PolylogExtractors.Stagger.Walk

end

/-! ## A large-deviation bound for sparse hits at prescribed times -/

section

namespace PolylogExtractors.Stagger.Walk
open Finset Grid

variable {a r : ℕ}

/-- The test at time i is applied to the state before the ith stride. -/
@[expose] def hits (t : ℕ) (S : Fin r → Finset (Site a))
    (x : Site a) (z : Fin r → Word (t*5)) :=
  ∑ i, if path (stride t) z x i.val ∈ S i then 1 else (0:ℕ)

theorem hits_succ (t : ℕ) (S : Fin (r+1) → Finset (Site a))
    (x : Site a) (b : Word (t*5)) (z : Fin r → Word (t*5)) :
    hits t S x (Fin.cons b z) =
      (if x ∈ S 0 then 1 else 0) + hits t (fun i => S i.succ) (stride t b x) z := by
  rw [hits, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, path_head]
  rfl

/-- Mean of 2^(16·hits) for a walk from `x` sampled every `t` steps. -/
@[expose] def score (t : ℕ) (S : Fin r → Finset (Site a)) (x : Site a) :=
  avg (fun z => (2:ℝ)^(16 * hits t S x z))

theorem score_step (t : ℕ) (S : Fin (r+1) → Finset (Site a)) :
    score t S = fun x => (if x ∈ S 0 then (2:ℝ)^16 else 1) *
      mix t (score t (fun i => S i.succ)) x := by
  funext x
  rw [score, avg_cons, ← stride_mix, ← Avg.cmul]
  refine Avg.cong fun b => ?_
  rw [score, ← Avg.cmul]
  refine Avg.cong fun z => ?_
  rw [hits_succ, mul_add, pow_add]
  split <;> simp

theorem score_sq [NeZero a] (ha : 2 ≤ a) {t : ℕ} (ht : 2^60 ≤ t) (S : Fin r → Finset (Site a))
    (hs : ∀ i, 2^36 * (S i).card ≤ Fintype.card (Site a)) :
    energy (score t S) ≤ 2^r * (Fintype.card (Site a) : ℝ) := by
  induction r with
  | zero =>
    simp [energy, score, hits, Avg.const]
  | succ r ih =>
    conv_rhs => rw [pow_succ', mul_assoc]
    rw [score_step]
    exact (weighted ha _ ht (S 0) (hs 0)).trans
      (mul_le_mul_of_nonneg_left (ih (fun i => S i.succ) (fun i => hs i.succ)) (by norm_num))

end PolylogExtractors.Stagger.Walk

end

/-! ## A tail bound for sparse hits along the walk -/

section

namespace PolylogExtractors.Stagger.Walk
open Finset Grid
variable {a r : ℕ} [NeZero a]

theorem score_avg (ha : 2 ≤ a) {t : ℕ} (ht : 2^60 ≤ t) (S : Fin r → Finset (Site a))
    (hs : ∀ i, 2^36 * (S i).card ≤ Fintype.card (Site a))
    {b : ℕ} (hb : r = b+b) :
    avg (score t S) ≤ (2:ℝ)^b := by
  have h := (mean_bound (score t S)).trans (score_sq ha ht S hs)
  rw [mul_comm ((2:ℝ)^r), show (2:ℝ)^r = ((2:ℝ)^b)^2 by rw [hb, pow_add, sq]] at h
  have u := le_of_mul_le_mul_left h (by positivity)
  exact le_of_sq_le_sq u (by positivity)

/-- At most a 2^(-r/2) fraction of the walks meet r/16 of the sparse sets. -/
theorem hit_probability (ha : 2 ≤ a) {t : ℕ} (ht : 2^60 ≤ t)
    (S : Fin r → Finset (Site a)) (hs : ∀ i, 2^36 * (S i).card ≤ Fintype.card (Site a))
    {b : ℕ} (hb : r = b+b) :
    avg (fun x => avg fun z => if r ≤ 16 * hits t S x z then (1:ℝ) else 0) ≤ 1 / 2^b := by
  have h :
      (2:ℝ)^r * avg (fun x => avg fun z => if r ≤ 16 * hits t S x z then (1:ℝ) else 0) ≤
        avg (score t S) := by
    rw [← Avg.cmul]
    refine Avg.mono fun x => ?_
    rw [← Avg.cmul, score]
    refine Avg.mono fun z => ?_
    split
    · rw [mul_one]
      exact pow_le_pow_right₀ (by norm_num) (by assumption)
    · rw [mul_zero]
      positivity
  have q := h.trans (score_avg ha ht S hs hb)
  rw [show (2:ℝ)^r = 2^b * 2^b by rw [hb, pow_add], mul_assoc] at q
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact le_of_mul_le_mul_left (q.trans_eq (mul_one _).symm) (by positivity)

end PolylogExtractors.Stagger.Walk

end

/-! ## Using a seed as two independent words -/

section

namespace PolylogExtractors.Stagger.Walk

theorem seed_pair {m n : ℕ} (f : Word m → Word n → ℝ) :
    (avg fun w : Word (m+n) => f (window m 0 w) (window n m w)) =
      avg fun x => avg (f x) := by
  rw [← Grid.append_avg]
  simp only [Lengths.appended, Readout.window_append_right]

end PolylogExtractors.Stagger.Walk

end

/-! ## A binary-seeded sampler of offsets in a power-of-two interval -/

section

namespace PolylogExtractors.Stagger.Walk
open Finset Grid

/-- Bits for the initial cube point and `r` blocks of `t` moves. -/
@[expose] def bits (l t r : ℕ) := l*3 + r*(t*5)

/-- The first coordinate of a walk started uniformly on the cube. -/
@[expose] def sample (l t r : ℕ) (w : Word (bits l t r)) (i : Fin r) : Fin (2^l) :=
  let x := start l (window (l*3) 0 w)
  let z := Strip.unpack (r := r) (l := t*5) (window (r*(t*5)) (l*3) w)
  projected _ (path (stride t) z x i.val).1

theorem sampler {l t r b : ℕ} (hl : 2 ≤ 2^l) (ht : 2^60 ≤ t) (hr : r = b+b)
    (U : Fin r → Finset (Fin (2^l))) (hu : ∀ i, 2^36 * (U i).card ≤ 2^l) :
    avg (fun w => if r ≤ 16 * ∑ i, (if sample l t r w i ∈ U i then 1 else (0:ℕ))
      then (1:ℝ) else 0) ≤ 1/2^b := by
  let S := fun i => liftSet (U i)
  have h := hit_probability hl ht S (fun i => liftSet_small _ (hu i)) hr
  rw [← Avg.reindex (start l)] at h
  let f := fun (x : Word (l*3)) (z : Word (r*(t*5))) =>
    if r ≤ 16 * hits t S (start l x) (splitWords r (t*5) z) then (1 : ℝ) else 0
  refine le_trans (le_of_eq ?_) ((seed_pair f).le.trans ?_)
  · refine Avg.cong fun w => ?_
    simp only [f, sample, hits, S, liftSet, mem_filter, mem_univ, true_and]
    rfl
  refine le_trans (le_of_eq (Avg.cong fun x => ?_)) h
  rw [← Avg.reindex (splitWords r (t*5))]

end PolylogExtractors.Stagger.Walk

end
