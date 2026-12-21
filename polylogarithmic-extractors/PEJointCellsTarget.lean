module

public import Mathlib.Algebra.BigOperators.Field
public import PEBook
public import WalshRank

public section
noncomputable section

/-! # Low-error two-source and sumset extractors -/

section

open Classical

namespace PolylogExtractors

/-! ## Probability, binary words and uniform evaluation -/

namespace Context

/-- An admissible input, including the choice of an observation. -/
@[expose] def instanceLaw (p : Context) (μ ν : Word p.n → ℝ)
    (A : Word p.n → Word p.n → Word p.u) : Prop :=
  Source μ p.k₁ ∧ Source ν p.k₂ ∧ Allowed A p.ρ

end Context

end PolylogExtractors

end

/-! ## Statements for low-error two-source and sumset extraction -/

section

open Classical

namespace PolylogExtractors

/-- Right derivative on a unit interval. -/
@[expose] def marginal (z : ℝ) : ℝ :=
  (1 - (z - ⌊z⌋₊)) * pois z ⌊z⌋₊

/-- The two neighboring intervals and equal marginals. -/
@[expose] def Contact (lam q x y : ℝ) : Prop :=
  lam - 1 < x ∧ x < lam ∧ lam < y ∧ y < lam + 1 ∧
  q*x + (1-q)*y = lam ∧ marginal x = marginal y

/-- The noninteger contact values and their uniqueness at a fixed proportion. -/
@[expose] def TwoLevels : Prop :=
  ∀ J l : ℕ, 2 ≤ J → 1 ≤ l → ∀ z : Fin J → ℝ, Optimum l z →
    ∃ x y : ℝ, Set.range z = {x,y} ∧
      let q := (Nat.card {i // z i = x} : ℝ) / J
      Contact l q x y ∧ ∀ x' y' : ℝ, Contact l q x' y' → x' = x ∧ y' = y

/-- Allowed joint sign, with a separate pointwise rank condition. -/
@[expose] def Test {X Y : Type} (F : X → Y → ℝ) (ℓ : ℕ) : Prop :=
  (∀ x y, F x y = 1 ∨ F x y = -1) ∧ Low F ℓ

/-- An unnormalized finite expectation on a product of two sets. -/
@[expose] def onBox {X Y : Type} (μ : X → ℝ) (ν : Y → ℝ)
    (b : Finset X × Finset Y) (f : X → Y → ℝ) : ℝ :=
  ∑ x ∈ b.1, ∑ y ∈ b.2, μ x * ν y * f x y

/-- Probability of a rectangle. -/
@[expose] def boxMass {X Y : Type} (μ : X → ℝ) (ν : Y → ℝ)
    (b : Finset X × Finset Y) : ℝ := onBox μ ν b (fun _ _ => 1)

/-- The affine span as the set satisfying every parity identity on the support.
    The definition uses arbitrary constants, including the empty-support case. -/
@[expose] def hull {t : ℕ} (S : Set (Word t)) : Set (Word t) :=
  {z | ∀ r : Word t, ∀ c : ℝ, (∀ w ∈ S, phase r w = c) → phase r z = c}

/-- An affine binary map, with a free translation. -/
@[expose] def AffineWord {n l : ℕ} (f : Word n → Word l) : Prop :=
  ∃ (L : Word n →ₗ[ZMod 2] Word l) (c : Word l), ∀ z, f z = L z + c

/-- Probability of an accepted test under a two-sided product law.
    The test is allowed to see the numerical seed. -/
@[expose] def uniformError {k p d : ℕ} (E : Word d → Word k → Word p) (h a : ℕ) : Prop :=
  ∀ μ : Word k → ℝ, Source μ h →
    distance (fair d) μ (fun _ _ => 1) (fun s _ => s) E ≤ 1/(2:ℝ)^a

/-- No polylogarithmic lower bound is needed for the extra-bit criterion. -/
@[expose] def Context.halfDomain (p : Context) (mode : Mode) : Prop :=
  p.k₁ ≤ p.n ∧ p.k₂ ≤ p.n ∧ (mode = .sum → p.k₁ = p.k₂) ∧ p.u < p.small

/-- A binary transcript whose individual fibers are rectangles. -/
@[expose] def RectangleTranscript : Prop :=
  ∀ n u : ℕ, ∀ A : Word n → Word n → Word u,
    (∀ i, ∃ S T : Set (Word n), ∀ x y, A x y = i ↔ x ∈ S ∧ y ∈ T) →
    Allowed A 0

end PolylogExtractors

end

/-! ## Cell laws at the joint-rank threshold -/

section

open Classical
namespace PolylogExtractors.JointCells

abbrev M (p : CellCase) : ℝ := 2^(p.u+p.r)
variable {p : CellCase} {m : Mode}

end PolylogExtractors.JointCells

end

/-! ## Finite averages and iterated sampling -/

section

open Classical

namespace PolylogExtractors

namespace Avg

open Finset

variable {X Y : Type} [Fintype X] [Fintype Y]

theorem cong {f g : X → ℝ} (h : ∀ x, f x = g x) : avg f = avg g :=
  congrArg avg (funext h)

theorem mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

theorem nonneg {f : X → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f :=
  div_nonneg (sum_nonneg fun i _ => h i) (Nat.cast_nonneg _)

theorem czero : avg (fun _ : X => (0:ℝ)) = 0 := by simp [avg]

theorem const [Nonempty X] (r : ℝ) : avg (fun _ : X => r) = r := by
  have hx : (0:ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hx.ne'

theorem le [Nonempty X] {r : ℝ} {f : X → ℝ} (h : ∀ x, f x ≤ r) : avg f ≤ r :=
  (mono (g := fun _ => r) h).trans_eq (const _)

theorem ge [Nonempty X] {r : ℝ} {f : X → ℝ} (h : ∀ x, r ≤ f x) : r ≤ avg f :=
  le_trans (const (X := X) r).symm.le (mono h)

theorem below [Nonempty X] (f : X → ℝ) : ∃ x, f x ≤ avg f := by
  obtain ⟨x,_,hx⟩ := exists_min_image univ f univ_nonempty
  exact ⟨x,ge fun y => hx y (mem_univ y)⟩

theorem above [Nonempty X] (f : X → ℝ) : ∃ x, avg f ≤ f x := by
  obtain ⟨x,_,hx⟩ := exists_max_image univ f univ_nonempty
  exact ⟨x,le fun y => hx y (mem_univ y)⟩

theorem add (f g : X → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  rw [avg, sum_add_distrib, add_div]
  rfl

theorem sub (f g : X → ℝ) : avg (fun x => f x - g x) = avg f - avg g := by
  rw [avg, sum_sub_distrib, sub_div]
  rfl

theorem cmul (r : ℝ) (f : X → ℝ) : avg (fun x => r * f x) = r * avg f := by
  simp only [avg, ← mul_sum, mul_div_assoc]

theorem mulc (f : X → ℝ) (r : ℝ) : avg (fun x => f x * r) = avg f * r := by
  simp only [avg, ← sum_mul, div_mul_eq_mul_div]

theorem div (f : X → ℝ) (r : ℝ) : avg (fun x => f x / r) = avg f / r := by
  simp only [div_eq_mul_inv, mulc]

theorem interchange (f : X → Y → ℝ) :
    avg (fun x => avg (f x)) = avg (fun y => avg fun x => f x y) := by
  simp only [avg, ← sum_div]
  rw [sum_comm, div_right_comm]

theorem product (f : X × Y → ℝ) : avg f = avg (fun x => avg fun y => f (x,y)) := by
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div]
  rw [div_div, mul_comm]

theorem sum {I : Type} (s : Finset I) (f : X → I → ℝ) :
    avg (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, avg (fun x => f x i) := by
  simp only [avg, ← sum_div]
  rw [sum_comm]

theorem reindex (e : X ≃ Y) (f : Y → ℝ) : avg (fun x => f (e x)) = avg f := by
  rw [avg, Equiv.sum_comp, Fintype.card_congr e]
  rfl

theorem abs_le (f : X → ℝ) : |avg f| ≤ avg (fun x => |f x|) := by
  unfold avg
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card X) : (0:ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem square [Nonempty X] (f : X → ℝ) : avg f ^ 2 ≤ avg fun x => f x ^ 2 := by
  have h := ge (X := X) (f := fun x => f x ^ 2 - 2*avg f*f x + avg f ^ 2)
    (r := 0) (fun x => by nlinarith [sq_nonneg (f x - avg f)])
  rw [add, sub, cmul, const] at h
  linarith

end Avg
end PolylogExtractors

end

/-! ## Finite tests for distance, including signed inputs -/

section

open Classical

namespace PolylogExtractors

namespace TV

open Finset

variable {X Y R : Type} [Fintype X] [Fintype Y] [Fintype R] {m : ℕ}

theorem card (m : ℕ) : Fintype.card (Word m) = 2^m := by
  simp [Word, ZMod.card]

theorem card_real (m : ℕ) : (Fintype.card (Word m):ℝ) = 2^m := by
  rw [card]
  norm_cast

/-- The best advantage over indicators is half the absolute mass for a
    signed measure of total mass zero. -/
theorem positive {a : X → ℝ} (h : ∑ x, a x = 0) :
    ∑ x, pos (a x) = (∑ x, |a x|) / 2 := by
  have e (r : ℝ) : pos r = (r + |r|)/2 := by
    rcases le_total r 0 with hr | hr
    · rw [pos, max_eq_right hr, abs_of_nonpos hr]; ring
    · rw [pos, max_eq_left hr, abs_of_nonneg hr]; ring
  simp only [e, ← sum_div, sum_add_distrib, h, zero_add]

/-- Mass at a specific observable value and output. -/
@[expose] def gap (p : X → ℝ) (q : Y → ℝ) (w : X → Y → ℝ) (keep : X → Y → R)
    (out : X → Y → Word m) (r : R) (z : Word m) : ℝ :=
  ∑ x, ∑ y, if keep x y = r then p x * q y * w x y *
    ((if out x y = z then 1 else 0) - 1/(2:ℝ)^m) else 0

omit [Fintype R] in
theorem gap_zero (p : X → ℝ) (q : Y → ℝ) (w : X → Y → ℝ)
    (keep : X → Y → R) (out : X → Y → Word m) (r : R) :
    ∑ z, gap p q w keep out r z = 0 := by
  unfold gap
  rw [← sum_comm_cycle]
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  by_cases h : keep x y = r
  · simp only [ite_eq_left h, ↓reduceIte, ← mul_sum, sum_sub_distrib, sum_ite_eq, mem_univ,
      sum_const, nsmul_eq_mul, card_univ, card_real]
    field_simp
    ring
  · simp [h]

theorem dist_eq (p : X → ℝ) (q : Y → ℝ) (w : X → Y → ℝ)
    (keep : X → Y → R) (out : X → Y → Word m) :
    distance p q w keep out = ∑ r, ∑ z, pos (gap p q w keep out r z) := by
  simp_rw [positive (gap_zero p q w keep out _), ← sum_div]
  rfl

/-- Advantage of a bounded test after centering in the output variable. -/
@[expose] def score (p : X → ℝ) (q : Y → ℝ) (w : X → Y → ℝ)
    (keep : X → Y → R) (out : X → Y → Word m) (T : R → Word m → ℝ) : ℝ :=
  ∑ x, ∑ y, p x * q y * w x y * (T (keep x y) (out x y) - avg (T (keep x y)))

theorem score_eq (p : X → ℝ) (q : Y → ℝ) (w : X → Y → ℝ)
    (keep : X → Y → R) (out : X → Y → Word m) (T : R → Word m → ℝ) :
    score p q w keep out T = ∑ r, ∑ z, gap p q w keep out r z * T r z := by
  unfold gap score
  simp only [sum_mul]
  rw [sum_comm_cycle]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm_cycle]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  simp only [ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte, mul_assoc, ← mul_sum,
    sub_mul, sum_sub_distrib, one_mul, avg, card_real]
  simp [div_eq_mul_inv, mul_comm]

theorem bounded {p : X → ℝ} {q : Y → ℝ} {w : X → Y → ℝ}
    {keep : X → Y → R} {out : X → Y → Word m} {T : R → Word m → ℝ}
    (h : ∀ r z, 0 ≤ T r z ∧ T r z ≤ 1) :
    score p q w keep out T ≤ distance p q w keep out := by
  rw [score_eq, dist_eq]
  refine sum_le_sum fun r _ => sum_le_sum fun z _ => ?_
  rcases le_total (gap p q w keep out r z) 0 with he|he
  · exact (mul_nonpos_of_nonpos_of_nonneg he (h r z).1).trans (le_max_right _ _)
  exact (mul_le_of_le_one_right he (h r z).2).trans (le_max_left _ _)

theorem optimal (p : X → ℝ) (q : Y → ℝ) (w : X → Y → ℝ)
    (keep : X → Y → R) (out : X → Y → Word m) :
    ∃ T : R → Word m → ℝ, (∀ r z, 0 ≤ T r z ∧ T r z ≤ 1) ∧
      score p q w keep out T = distance p q w keep out := by
  refine ⟨fun r z => if 0 < gap p q w keep out r z then 1 else 0,
    fun r z => by dsimp only; split <;> simp, ?_⟩
  rw [score_eq, dist_eq]
  refine sum_congr rfl fun r _ => sum_congr rfl fun z _ => ?_
  split
  · next h => rw [mul_one, pos, max_eq_left h.le]
  · next h => rw [mul_zero, pos, max_eq_right (le_of_not_gt h)]

end TV
end PolylogExtractors

end

/-! ## Targets at all observation indices, including empty classes -/

section

open Classical Finset
namespace PolylogExtractors.JointCells

variable {p : CellCase} {m : Mode}

@[expose] def mass (A : Obs p) (r : p.Row m) : ℝ :=
  ∑ x : Word p.k₁, ∑ y : Word p.k₂,
    if p.tag m y = r.1 ∧ A x y = r.2 then 1 else 0

@[expose] def mean (A : Obs p) (r : p.Row m) : ℝ := M p * mass A r / 2^(p.available m)

theorem target_eq (A : Obs p) (z : p.Trial m) : CellTable.target p m A z = mean A z.1 := by
  unfold CellTable.target mean M mass
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,← sum_boole,Fintype.sum_prod_type]

theorem tag_count (p : CellCase) (m : Mode) (t : Word (p.disclosed m)) :
    (∑ _x : Word p.k₁, ∑ y : Word p.k₂, if p.tag m y = t then (1:ℝ) else 0) =
      2^(p.available m) := by
  cases m
  · have e (y : Word p.k₂) : p.tag .pair y = t := by
      funext i
      exact Fin.elim0 i
    simp only [e, ↓reduceIte, sum_const,card_univ,nsmul_eq_mul,TV.card_real,mul_one,
      Context.available,pow_add]
  · have h : (∑ y : Word p.k₂, if p.tag true y = t then (1:ℝ) else 0) = 1 := by
      calc
        _ = (if p.tag true t = t then (1:ℝ) else 0) :=
          sum_eq_single_of_mem t (mem_univ _) (fun _ _ h => ite_eq_right h)
        _ = 1 := ite_eq_left rfl
    simp only [h,sum_const,card_univ,nsmul_eq_mul,TV.card_real,mul_one,Context.available]

theorem mean_bounds (A : Obs p) (r : p.Row m) : 0 ≤ mean A r ∧ mean A r ≤ M p := by
  have lower : 0 ≤ mass A r :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num
  have upper : mass A r ≤ (2:ℝ)^(p.available m) := by
    rw [← tag_count p m r.1]
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    split_ifs <;> first | norm_num1; done | tauto
  have hm : 0 ≤ M p := by unfold M; positivity
  unfold mean
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left upper hm)⟩

theorem row_mean (A : Obs p) (m : Mode) (t : Word (p.disclosed m)) :
    avg (fun i => mean (m := m) A (t,i)) = load p := by
  have count : (∑ i, mass (m := m) A (t,i)) = (2:ℝ)^(p.available m) := by
    unfold mass
    rw [sum_comm,← tag_count p m t]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : p.tag m y = t <;> simp [h]
  rw [avg,TV.card_real]
  simp only [mean,← sum_div,← mul_sum,count,M,load,pow_add]
  field_simp

theorem total_mean (A : Obs p) (m : Mode) : avg (CellTable.target p m A) = load p := by
  rw [Avg.product]
  simp only [target_eq,Avg.const]
  rw [Avg.product]
  simp only [row_mean,Avg.const]

end PolylogExtractors.JointCells

end
