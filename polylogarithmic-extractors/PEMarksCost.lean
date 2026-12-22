module

public import Mathlib.Data.Fintype.Perm
public import PEShortfallSymmetry

public section
noncomputable section

/-! # The normalized Poisson peaks decrease by unit steps -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Real Poisson
variable {j m : ℕ} {x : ℝ}

/-- Poisson shortfall at mean j+½ normalized by the square root of that mean. -/
@[expose] def peakValue (j : ℕ) := loss (j+1/2:ℝ) / √(j+1/2:ℝ)

theorem peak_pos (j : ℕ) : 0 < peakValue j :=
  div_pos (loss_pos (by positivity)) (by positivity)

theorem log_deficit (h : 0 < x) (t : ⌊x⌋₊ = j) :
    log (loss x / √x) = -x + (j+1/2:ℝ)*log x - log j.factorial := by
  rw [log_div (loss_pos h).ne' (by positivity),at_floor h.le,t,
    log_mul h.ne' (mass_pos h j).ne',log_mass h,log_sqrt h.le]
  ring

theorem floor_half (j : ℕ) : ⌊(j+1/2:ℝ)⌋₊ = j :=
  (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith,by linarith⟩

end PolylogExtractors.Shortfall

end

/-! ## Control at every mean above a lower bound -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Real Poisson
variable {m : ℕ} {x : ℝ}

theorem peak_mono : Antitone peakValue := by
  refine antitone_nat_of_succ_le fun i => ?_
  rw [← log_le_log_iff (peak_pos _) (peak_pos _),peakValue,peakValue,
    log_deficit (by positivity) (floor_half _),log_deficit (by positivity) (floor_half _),
    Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul (by positivity) (by positivity)]
  have t := symmetric_log (show 0 < (i+1/2:ℝ) by positivity)
  rw [show (i:ℝ)+1/2+1/2 = i+1 by ring,add_right_comm (i:ℝ) (1/2) 1] at t
  linarith

theorem peak_cap (h : 0 < x) (a : (m:ℝ) ≤ x) :
    loss x / √x ≤ peakValue m := by
  let j := ⌊x⌋₊
  let v := (j+1/2:ℝ)
  have b : m ≤ j := Nat.le_floor a
  have t : 0 < v := by unfold v; positivity
  have l : log x - log v ≤ (x-v)/v := by
    rw [← log_div h.ne' t.ne',sub_div,div_self t.ne']
    exact log_le_sub_one_of_pos (by positivity)
  refine le_trans ?_ (peak_mono b)
  rw [← log_le_log_iff (div_pos (loss_pos h) (by positivity)) (peak_pos _),peakValue,
    log_deficit h (show ⌊x⌋₊ = j by rfl),log_deficit (by positivity) (floor_half _)]
  have q := (le_div_iff₀ t).mp l
  unfold v at q
  linarith

end PolylogExtractors.Shortfall

end

/-! ## A rational test for the half-integer heights -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Real Poisson
variable {j : ℕ} {c : ℝ}

theorem peak_arithmetic (a : 0 ≤ c)
    (b : (j+1/2:ℝ)^(2*j+1) ≤ c^2*(j.factorial:ℝ)^2*2.718281^(2*j+1)) :
    peakValue j ≤ c := by
  let x := (j+1/2:ℝ)
  have h : 0 < x := by unfold x; positivity
  have e : exp x ^ 2 = exp 1 ^ (2*j+1) := by
    rw [← exp_natCast_mul,← exp_natCast_mul]
    congr 1
    unfold x
    push_cast
    ring
  have t : x^(2*j+1) ≤ c^2*(j.factorial:ℝ)^2 * exp x ^ 2 := by
    rw [e]
    exact b.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _) (by positivity))
  change loss x / √x ≤ c
  rw [at_floor h.le,floor_half,pois,exp_neg]
  apply le_of_sq_le_sq _ a
  rw [div_pow,sq_sqrt h.le]
  rw [pow_succ,pow_mul'] at t
  field_simp
  linarith only [t]

end PolylogExtractors.Shortfall

end

/-! ## Three upper constants and one lower constant -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Real Poisson

theorem peak_zero : peakValue 0 ≤ 0.43 :=
  peak_arithmetic (by norm_num) (by norm_num [Nat.factorial])

theorem peak_three : peakValue 3 ≤ 0.4038 :=
  peak_arithmetic (by norm_num) (by norm_num [Nat.factorial])

theorem peak_eleven : peakValue 11 ≤ 0.4005 :=
  peak_arithmetic (by norm_num) (by norm_num [Nat.factorial])

theorem root_sixteen {n : ℕ} (h : 16 ≤ n) : 0.3968 ≤ loss n / √(n:ℝ) := by
  refine le_trans ?_ (central_le (by decide : 1 ≤ 16) h)
  rw [at_floor (Nat.cast_nonneg _),Nat.floor_natCast,pois]
  norm_num [Nat.factorial]
  rw [exp_neg,show exp 16 = exp 1 ^ 16 by simp,
    show Real.sqrt 16 = 4 by rw [show (16:ℝ) = 4^2 by norm_num,sqrt_sq (by norm_num)]]
  have e := pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 16
  field_simp
  linarith only [e]

end PolylogExtractors.Shortfall

end

/-! ## Bounding a finite deficit by the two Poisson peaks -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Real Poisson
variable {R J m n : ℕ} {x a c d : ℝ} {z : Fin J → ℝ}

theorem above_peak (h : (m:ℝ) ≤ x) (p : peakValue m ≤ c) :
    loss x ≤ c * √x := by
  have t : 0 ≤ x := (Nat.cast_nonneg _).trans h
  rcases t.eq_or_lt with e|e
  · rw [← e,loss_zero,sqrt_zero,mul_zero]
  exact (div_le_iff₀ (by positivity)).mp ((peak_cap e h).trans p)

theorem cap_product (hr : 0 < R) (l : (m:ℝ) ≤ x) (r : (n:ℝ) ≤ R-x)
    (p : peakValue m ≤ c) (q : peakValue n ≤ d) :
    binLoss R x ≤ c*d/loss R * (√x * √(R-x:ℝ)) := by
  have h : 0 ≤ x := (Nat.cast_nonneg _).trans l
  have f : 0 ≤ (R:ℝ)-x := (Nat.cast_nonneg _).trans r
  have u := above_peak l p
  have v := above_peak r q
  rw [Bin.product hr h (sub_nonneg.mp f),div_mul_eq_mul_div,mul_mul_mul_comm c d]
  exact div_le_div_of_nonneg_right (mul_le_mul u v (loss_nn f) ((loss_nn h).trans u))
    (loss_nn (Nat.cast_nonneg _))

theorem at_best (hz : Best (binLoss R) a z) (hr : J*a ≤ R) (i : Fin J) :
    a-1 ≤ z i ∧ z i ≤ a+1 := by
  refine ⟨?_,Bin.near hz hr _⟩
  by_contra! t
  obtain ⟨j,hj⟩ := exists_above hz.1 (show z i < a by linarith)
  linarith only [hj,t,Bin.width hz hr j i]

end PolylogExtractors.Shortfall

end

/-! ## Cauchy's inequality for maximizing allocations -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Real Poisson
variable {R J m n : ℕ} {a c d : ℝ} {z : Fin J → ℝ}

theorem reflect_sum (hz : Feasible a z) (r : ∀ i, z i ≤ R) :
    ∑ i, √(z i) * √(R-z i:ℝ) ≤ J * √a * √(R-a:ℝ) := by
  refine (Real.sum_sqrt_mul_sqrt_le univ hz.1
    (fun i => sub_nonneg.mpr (r i))).trans_eq ?_
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,hz.2,
    ← mul_sub,sqrt_mul (Nat.cast_nonneg _),sqrt_mul (Nat.cast_nonneg _),
    mul_mul_mul_comm,← sq,sq_sqrt (Nat.cast_nonneg _),mul_assoc]

theorem average_bound (ha : 0 < a) (hr : 0 < R) (hj : 0 < J) (hz : Feasible a z)
    (l : ∀ i, (m:ℝ) ≤ z i) (r : ∀ i, (n:ℝ) ≤ R-z i)
    (p : peakValue m ≤ c) (q : peakValue n ≤ d) :
    binObjective R a z * √a ≤ c*d * √(R-a:ℝ)/loss R := by
  have u := sum_le_sum (s := univ) (fun i _ => cap_product hr (l i) (r i) p q)
  rw [← mul_sum] at u
  have tc := (peak_pos _).trans_le p
  have td := (peak_pos _).trans_le q
  have b := loss_pos (show 0 < (R:ℝ) by positivity)
  have w := reflect_sum hz (R := R)
    (fun i => sub_nonneg.mp ((Nat.cast_nonneg _).trans (r i)))
  have e := u.trans (mul_le_mul_of_nonneg_left w (by positivity))
  rw [binObjective]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right e (by positivity))
    (sqrt_nonneg a)).trans_eq ?_
  field_simp
  rw [sq_sqrt ha.le]

end PolylogExtractors.Shortfall

end

/-! ## A sufficient numerical condition for the extra bit -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Real Poisson
variable {R J m n : ℕ} {a c d t : ℝ}

theorem threshold (ha : 0 < a) (hr : 0 < R) (hj : 0 < J) (fit : J*a ≤ R)
    (bounds : ∀ x : ℝ, 0 ≤ x → x ≤ R → a-1 ≤ x → x ≤ a+1 →
      (m:ℝ) ≤ x ∧ (n:ℝ) ≤ R-x)
    (p : peakValue m ≤ c) (q : peakValue n ≤ d)
    (ht : 0 ≤ t) (low : t ≤ loss R / √(R:ℝ))
    (num : (c*d)^2 * (R-a:ℝ) ≤ (0.3535*t)^2 * R) :
    phi R J a * √a ≤ 0.3535 := by
  obtain ⟨z,w,e⟩ := Bin.attain R J ha.le
  have l (i : Fin J) := bounds (z i) (w.1.1 i) (Bin.bounded w.1 fit i)
    (at_best w fit i).1 (at_best w fit i).2
  rw [e]
  refine (average_bound ha hr hj w.1 (fun i => (l i).1) (fun i => (l i).2) p q).trans ?_
  rw [div_le_iff₀ (loss_pos (by positivity))]
  have b := (le_div_iff₀ (by positivity)).mp low
  refine le_trans ?_ (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 0.3535))
  rw [← mul_assoc]
  have v : a ≤ (R:ℝ) := (le_mul_of_one_le_left ha.le (by exact_mod_cast hj : (1:ℝ) ≤ J)).trans fit
  apply le_of_sq_le_sq _ (by positivity)
  rwa [mul_pow,mul_pow (0.3535*t),sq_sqrt (sub_nonneg.mpr v),sq_sqrt (Nat.cast_nonneg _)]

end PolylogExtractors.Shortfall

end

/-! ## One shuffle gives the correct marginal on every part -/

section

open Classical

namespace PolylogExtractors

namespace Urn

open Finset

variable {X : Type} [Fintype X] {s t i n R B j : ℕ} {μ : ℝ}

/-- All draws of a prescribed size. -/
abbrev draws (X : Type) [Fintype X] (s : ℕ) := powersetCard s (univ : Finset X)

/-- Average over the draws, or zero if no draw has size `s`. -/
@[expose] def trial (s : ℕ) (f : Finset X → ℝ) :=
  (∑ A ∈ draws X s, f A) / (Fintype.card X).choose s

theorem mem_draws {A : Finset X} : A ∈ draws X s ↔ A.card = s := by
  simp [draws]

theorem sum_perm (s : ℕ) (f : Finset X → ℝ) (π : Equiv.Perm X) :
    ∑ A ∈ draws X s, f (A.map π.toEmbedding) = ∑ A ∈ draws X s, f A := by
  refine sum_nbij (Finset.map π.toEmbedding) (by simp)
    (map_injective _).injOn ?_ (fun _ _ => rfl)
  intro A h
  refine ⟨A.map π.symm.toEmbedding,?_,?_⟩
  · simpa only [mem_coe,mem_draws,card_map] using h
  · apply eq_of_subset_of_card_le _ (by simp)
    intro x hx
    rcases mem_map.mp hx with ⟨y,hy,rfl⟩
    rcases mem_map.mp hy with ⟨z,hz,rfl⟩
    simpa using hz

theorem transitive {A B : Finset X} (h : B.card = A.card) :
    ∃ π : Equiv.Perm X, B.map π.toEmbedding = A := by
  let e := Fintype.equivOfCardEq
    (show Fintype.card B = Fintype.card A by simpa using h)
  refine ⟨e.extendSubtype,eq_of_subset_of_card_le ?_ (by simp [h])⟩
  intro x hx
  rcases mem_map.mp hx with ⟨y,hy,rfl⟩
  exact e.extendSubtype_mem y hy

theorem marginal (A : Finset X) (f : Finset X → ℝ) :
    avg (fun π : Equiv.Perm X => f (A.map π.toEmbedding)) = trial A.card f := by
  let g := fun B : Finset X => avg fun π : Equiv.Perm X => f (B.map π.toEmbedding)
  have same (B : Finset X) (hb : B ∈ draws X A.card) : g B = g A := by
    obtain ⟨τ,r⟩ := transitive (mem_draws.mp hb)
    unfold g
    rw [← r,← Avg.reindex (Equiv.mulRight τ) (fun π => f (B.map π.toEmbedding))]
    exact Avg.cong fun π => by rw [map_map]; rfl
  have h : (∑ B ∈ draws X A.card, g B) = ∑ B ∈ draws X A.card, f B := by
    unfold g
    rw [← Avg.sum]
    simp only [sum_perm,Avg.const]
  rw [sum_congr rfl same,sum_const,nsmul_eq_mul,card_powersetCard,card_univ] at h
  unfold trial
  exact (eq_div_iff (by exact_mod_cast
    (Nat.choose_pos A.card_le_univ).ne')).mpr ((mul_comm _ _).trans h)

end Urn
end PolylogExtractors

end

/-! ## Marked points and the deficit in one sample -/

section

open Classical

namespace PolylogExtractors

namespace Urn

open Finset

variable {X : Type} [Fintype X] {s t i n R B j : ℕ} {μ : ℝ}

variable [DecidableEq X]

/-- Integer weight at each possible row of the table. -/
@[expose] def mark (T : Finset X) (x : X) : ℕ := if x ∈ T then 1 else 0

omit [Fintype X] in
theorem mark_sum (A T : Finset X) : ∑ x ∈ A, mark T x = (A ∩ T).card := by
  unfold mark
  rw [sum_ite_mem A T (fun _ => (1:ℕ))]
  simp

/-- Expected deficit at threshold `μ` for the sampled row count, zero for no draws. -/
@[expose] def bill (s : ℕ) (μ : ℝ) (a : X → ℕ) :=
  trial s (fun A => pos (μ - ((∑ x ∈ A, a x : ℕ) : ℝ)))

end Urn
end PolylogExtractors

end

/-! ## Convexity and averaging of the positive part -/

section

open Classical

namespace PolylogExtractors

namespace Urn

open Finset

variable {X : Type} [Fintype X] {s t i n R B j : ℕ} {μ : ℝ}

theorem cross (d x y : ℝ) (a : 0 ≤ x) (b : 0 ≤ y) :
    pos (d-x) + pos (d-y) ≤ pos d + pos (d-x-y) := by
  simp only [pos,max_def]
  split_ifs <;> linarith

theorem bill_add {a b c d : X → ℕ}
    (v : ∀ A ∈ draws X s, pos (μ - ((∑ x ∈ A, a x : ℕ):ℝ)) +
      pos (μ - ((∑ x ∈ A, b x : ℕ):ℝ)) ≤ pos (μ - ((∑ x ∈ A, c x : ℕ):ℝ)) +
      pos (μ - ((∑ x ∈ A, d x : ℕ):ℝ))) :
    bill s μ a + bill s μ b ≤ bill s μ c + bill s μ d := by
  unfold bill trial
  rw [← add_div,← add_div,← sum_add_distrib,← sum_add_distrib]
  exact div_le_div_of_nonneg_right (sum_le_sum v) (by positivity)

end Urn
end PolylogExtractors

end
