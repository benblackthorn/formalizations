module

public import PERankUnionMatrix
import PESurplusGeneral
import WMultiMoments
import WMultiRank
import WMultiSuccess

public section
noncomputable section

/-! # Counting level assignments and charging each step of the product -/

section

open Classical Finset WalshRank.Product

namespace PolylogExtractors.Lift.Truncate

variable {X Y : Type} [Fintype Y] {a p k : ℕ} {q : ℝ}

/-- Each allowed tuple has weight at least 2 to the negative k. -/
theorem level_count (p k : ℕ) : ((bins (Fin p) k).card : ℝ) ≤ (2 : ℝ) ^ (k+p) := by
  let w (j : Fin p → Level k) : ℝ := ∏ i, ((2 : ℝ) ^ (j i).val)⁻¹
  calc
    _ = ∑ _j ∈ bins (Fin p) k, (1 : ℝ) := by simp
    _ ≤ ∑ j ∈ bins (Fin p) k, (2 : ℝ) ^ k * w j := by
      refine sum_le_sum fun j hj => ?_
      unfold w
      rw [prod_inv_distrib, prod_pow_eq_pow_sum, le_mul_inv_iff₀ (by positivity), one_mul]
      exact pow_le_pow_right₀ one_le_two (mem_filter.mp hj).2
    _ ≤ ∑ j : Fin p → Level k, (2 : ℝ) ^ k * w j :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ =>
        mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity)
    _ = (2 : ℝ) ^ k * ∏ _i : Fin p, ∑ j : Level k, ((2 : ℝ) ^ j.val)⁻¹ := by
      rw [← mul_sum, Fintype.prod_sum (fun (_ : Fin p) (j : Level k) => ((2 : ℝ) ^ j.val)⁻¹)]
    _ ≤ (2 : ℝ) ^ k * ∏ _i : Fin p, (2 : ℝ) :=
      mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => by positivity)
        (fun _ _ => level_sum k)) (by positivity)
    _ = _ := by rw [pow_add]; simp

private theorem diff_rank (A : ℕ → Matrix X Y ℂ) (hq : 2 ≤ q)
    (hr : ∀ j, ((A j).rank : ℝ) ≤ q ^ (6*(a+j))) (j : ℕ) :
    ((diff A j).rank : ℝ) ≤ q ^ (6*(a+j)+1) := by
  have h1 : 1 ≤ q := one_le_two.trans hq
  let B := if 0 < j then A (j-1) else 0
  have hb : (B.rank : ℝ) ≤ q ^ (6*(a+j)) := by
    unfold B
    split
    · exact (hr _).trans (pow_le_pow_right₀ h1 (by omega))
    · simp only [Matrix.rank_zero, Nat.cast_zero]
      exact pow_nonneg (zero_le_one.trans h1) _
  have neg : (-B).rank = B.rank := by
    rw [← neg_one_smul ℂ B]
    exact Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr one_ne_zero))
  change ((A j - B).rank : ℝ) ≤ _
  rw [sub_eq_add_neg, pow_succ]
  refine (Nat.cast_le.mpr (add_rank _ _)).trans ?_
  rw [Nat.cast_add, neg]
  refine (add_le_add (hr j) hb).trans ?_
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left hq (pow_nonneg (zero_le_one.trans h1) _)

theorem term_rank (A : ℕ → Matrix X Y ℂ) (hq : 2 ≤ q)
    (hr : ∀ j, ((A j).rank : ℝ) ≤ q ^ (6*(a+j))) (j : Fin p → Level k)
    (hj : j ∈ bins (Fin p) k) :
    ((term A j).rank : ℝ) ≤ q ^ (6*(p*a+k)+p) := by
  refine (Nat.cast_le.mpr (product_rank (fun i => diff A (j i).val))).trans ?_
  rw [Nat.cast_prod]
  refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
    (fun i _ => diff_rank A hq hr (j i).val)).trans ?_
  rw [prod_pow_eq_pow_sum, sum_add_distrib, ← mul_sum, sum_add_distrib]
  have hsum : (∑ i, (j i).val) ≤ k := (mem_filter.mp hj).2
  apply pow_le_pow_right₀ (one_le_two.trans hq)
  simpa only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using
    Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.add_le_add_left hsum (p*a))) p

end PolylogExtractors.Lift.Truncate

end

/-! ## The cost of the common row restriction and the total level budget -/

section

open Classical Finset WalshRank.Product

namespace PolylogExtractors.Lift.Truncate

variable {X Y : Type} [Fintype X] [Fintype Y] {p k a : ℕ} {D : ℝ}

/-- Suppress all excluded rows, uniformly over the precision. -/
@[expose] def restricted (G : X → Bool) (A : ℕ → Matrix X Y ℂ)
    (p k : ℕ) : Matrix X (Fin p → Y) ℂ :=
  Matrix.diagonal (fun x => if G x then (1 : ℂ) else 0) * cutoff A p k

/-- At most `2^(k+p)` terms occur, each with rank at most `2^(D(6(pa+k)+p))`.
    The row mask does not increase the rank. -/
theorem restricted_rank (G : X → Bool) (A : ℕ → Matrix X Y ℂ) (hd : 1 ≤ D)
    (hpk : p ≤ k) (hpa : p*a ≤ k)
    (hr : ∀ j, ((A j).rank : ℝ) ≤ (2 : ℝ) ^ (D * ↑(6*(a+j)))) :
    ((restricted G A p k).rank : ℝ) ≤ (2 : ℝ) ^ (15*D*k) := by
  let q := (2 : ℝ) ^ D
  have hq : 2 ≤ q := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (one_le_two : (1 : ℝ) ≤ 2) hd
  have hq0 : 0 ≤ q := zero_le_two.trans hq
  have hr' (j : ℕ) : ((A j).rank : ℝ) ≤ q ^ (6*(a+j)) := by
    unfold q
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    exact hr j
  unfold restricted
  refine (Nat.cast_le.mpr (Matrix.rank_mul_le_right _ _)).trans ?_
  unfold cutoff
  refine (Nat.cast_le.mpr (sum_rank _ _)).trans ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _j ∈ bins (Fin p) k, q ^ (6*(p*a+k)+p) := sum_le_sum (term_rank A hq hr')
    _ = ((bins (Fin p) k).card : ℝ) * q ^ (6*(p*a+k)+p) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ q ^ (k+p) * q ^ (6*(p*a+k)+p) :=
      mul_le_mul_of_nonneg_right
        ((level_count p k).trans (pow_le_pow_left₀ zero_le_two hq _)) (pow_nonneg hq0 _)
    _ ≤ q ^ (15*k) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (one_le_two.trans hq) (by omega)
    _ = _ := by
      unfold q
      rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
      push_cast
      congr 1
      ring

end PolylogExtractors.Lift.Truncate

end

/-! ## Doubling each level to take the second exponential moment -/

section

open Classical Finset WalshRank.Product

namespace PolylogExtractors.Lift.Truncate

variable {Y : Type} [Fintype Y] {ν : Y → ℝ} {a k : ℕ}

/-- Count a bad level twice. The moment lemma on this longer list
then controls the square of the usual exponential weight. -/
theorem second_moment (hν : Source ν 0) (ha : 1 ≤ a) (bad : Y → Level k → Prop)
    (he : ∀ j, (∑ y, if bad y j then ν y else 0) ≤ 1 / (2 : ℝ) ^ (4*(a+j.val))) :
    (∑ y, ν y * (2 : ℝ) ^ (2 * lastFailure (bad y))) ≤ 2 := by
  let twice (y : Y) (l : Level (2*k+1)) := bad y ⟨l.val/2, by omega⟩
  have he' (l : Level (2*k+1)) :
      (∑ y, if twice y l then ν y else 0) ≤ ((2 : ℝ) ^ (2 * (l.val + 1)))⁻¹ := by
    refine le_trans (he ⟨l.val/2, by omega⟩) ?_
    rw [one_div]
    apply (inv_le_inv₀ (by positivity) (by positivity)).2
    exact pow_le_pow_right₀ one_le_two (by dsimp; omega)
  refine le_trans ?_ (failure_moment ν hν.1 hν.2.1 twice he' (level_sum _))
  refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ one_le_two ?_) (hν.1 y)
  obtain ⟨j, _, hj⟩ := exists_mem_eq_sup univ univ_nonempty
    (fun j : Level k => if bad y j then j.val + 1 else 0)
  unfold lastFailure
  rw [hj]
  let l : Level (2*k+1) := ⟨2*j.val+1, by omega⟩
  refine le_trans ?_ (le_sup (f := fun l => if twice y l then l.val + 1 else 0) (mem_univ l))
  have ht : twice y l = bad y j := by
    unfold twice
    congr 1
    exact Fin.ext (by dsimp [l]; omega)
  rw [ht]
  split <;> dsimp [l] <;> omega

end PolylogExtractors.Lift.Truncate

end

/-! ## Entrywise correctness from the last erroneous levels -/

section

open Classical Finset WalshRank.Product

namespace PolylogExtractors.Lift.Truncate

variable {X Y : Type} {p k : ℕ}

/-- The square-matrix telescoping identity applies to one scalar entry
at a time. Take the index type of each matrix to be the zero-bit words. -/
theorem cutoff_correct (A : ℕ → Matrix X Y ℂ) (x : X) (y : Fin p → Y) (f : Y → ℝ)
    (h : (∑ i, lastFailure (R := k) (fun j => A j.val x (y i) ≠ (f (y i) : ℂ))) ≤ k) :
    cutoff A p k x y = (↑(∏ i, f (y i)) : ℂ) := by
  let M (i : Fin p) (j : Level k) : WalshRank.CM 0 :=
    Matrix.of fun _ _ => A j.val x (y i)
  let F (i : Fin p) : WalshRank.Table 0 := fun _ _ => f (y i)
  refine Eq.trans ?_ (estimate_correct M F 0 0 h)
  simp only [cutoff, estimate, Matrix.sum_apply, term, Matrix.of_apply]
  refine sum_congr rfl fun j _ => prod_congr rfl fun i _ => ?_
  by_cases hj : 0 < (j i).val <;> simp [diff, delta, M, hj]

end PolylogExtractors.Lift.Truncate

end

/-! ## Conditional accuracy of the truncated product on every retained row -/

section

open Classical Finset WalshRank.Product

namespace PolylogExtractors.Lift.Truncate

variable {X Y : Type} [Fintype Y] {ν : Y → ℝ} {p k a : ℕ}

/-- On one retained row, the columns are independent. Apply the
exponential budget bound to twice the last failure in each column. -/
theorem row_error (A : ℕ → Matrix X Y ℂ) (x : X) (f : Y → ℝ)
    (hν : Source ν 0) (ha : 1 ≤ a) (hpk : p ≤ k)
    (he : ∀ j, (∑ y, if A j x y = (f y : ℂ) then 0 else ν y) ≤ 1 / (2 : ℝ) ^ (4*(a+j))) :
    (∑ y : Fin p → Y, if cutoff A p k x y = (↑(∏ i, f (y i)) : ℂ) then 0
      else ∏ i, ν (y i)) ≤ 1 / (2 : ℝ) ^ k := by
  let bad (y : Y) (j : Level k) := A j.val x y ≠ (f y : ℂ)
  let J (_ : Fin p) (y : Y) := 2 * lastFailure (bad y)
  have hm (i : Fin p) : (∑ y, ν y * (2 : ℝ) ^ J i y) ≤ 2 := by
    refine second_moment hν ha bad fun j => le_trans ?_ (he j.val)
    refine sum_le_sum fun y _ => ?_
    by_cases h : A j.val x y = (f y : ℂ) <;> simp [bad, h]
  rw [one_div]
  have ho := over_budget (Ω := fun _ : Fin p => Y) (fun _ => ν) (fun _ => hν.1) J hm k
  rw [Subsingleton.elim (fun i j : Fin p => propDecidable (i = j))
    (inferInstance : DecidableEq (Fin p))] at ho
  refine le_trans ?_ ho
  refine sum_le_sum fun y _ => ?_
  by_cases h : Fintype.card (Fin p) + k < ∑ i, J i (y i)
  · rw [ite_eq_left h]
    split
    · exact prod_nonneg fun i _ => hν.1 (y i)
    · exact le_rfl
  rw [ite_eq_right h]
  have hl : (∑ i, lastFailure (bad (y i))) ≤ k := by
    simp only [J, Fintype.card_fin, ← mul_sum] at h
    omega
  rw [ite_eq_left (cutoff_correct A x y f hl)]

end PolylogExtractors.Lift.Truncate

end

/-! ## One-sided truncation for dependent errors on a grid -/

section

open Classical Finset

namespace PolylogExtractors.Lift

/-- A common row restriction costs at most 2^(-a) in mass. After this
restriction the p-fold column product admits every precision k ≥ pa
with log rank at most 15Dk. -/
theorem truncated {X Y : Type} [Fintype X] [Fintype Y]
    {μ : X → ℝ} {ν : Y → ℝ} {F : X → Y → ℝ} {D s : ℝ} {p a : ℕ}
    (hμ : Source μ 0) (hν : Source ν 0)
    (hd : 1 ≤ D) (hs : 1 ≤ s) (ha : s ≤ a) (hf : WalshApproximation μ ν F D s) :
    ∃ G : X → Bool, (∑ x, if G x then 0 else μ x) ≤ 1/(2:ℝ)^a ∧
      WalshApproximation μ (fun y : Fin p → Y => ∏ i, ν (y i))
        (fun x y => if G x then ∏ i, F x (y i) else 0) (15*D) (↑(p*a) : ℝ) := by
  have ha1 : 1 ≤ a := by exact_mod_cast hs.trans ha
  have level (j : ℕ) : s ≤ (↑(6*(a+j)) : ℝ) :=
    ha.trans (Nat.cast_le.mpr (by omega))
  choose A hr he using fun j => hf (6*(a+j)) (level j)
  let E (j : ℕ) (x : X) := ∑ y, if A j x y = (F x y : ℂ) then 0 else ν y
  have hn (j : ℕ) (x : X) : 0 ≤ E j x := by
    refine sum_nonneg fun y _ => ?_
    split
    · exact le_rfl
    · exact hν.1 y
  have he' (j : ℕ) : (∑ x, μ x * E j x) ≤ 1 / (2 : ℝ) ^ (6*(a+j)) := by
    simpa only [E, mul_sum, mul_ite, mul_zero] using he j
  obtain ⟨G, hm, hg⟩ := Truncate.filter_rows hμ ha1 E hn he'
  refine ⟨G, hm, ?_⟩
  intro k hk
  have hpa : p*a ≤ k := by exact_mod_cast hk
  have hpk : p ≤ k := (Nat.le_mul_of_pos_right p ha1).trans hpa
  refine ⟨Truncate.restricted G A p k, Truncate.restricted_rank G A hd hpk hpa hr, ?_⟩
  calc
    _ ≤ ∑ x, μ x * (1 / (2 : ℝ) ^ k) := by
      refine sum_le_sum fun x _ => ?_
      by_cases h : G x
      · have hx := Truncate.row_error A x (F x) hν ha1 hpk (hg x h)
        simpa only [Truncate.restricted, Matrix.diagonal_mul, h, ↓reduceIte, one_mul,
          mul_sum, mul_ite, mul_zero] using mul_le_mul_of_nonneg_left hx (hμ.1 x)
      · simp only [Truncate.restricted, Matrix.diagonal_mul, h,
          Bool.false_eq_true, ↓reduceIte, zero_mul,
          Complex.ofReal_zero, sum_const_zero]
        exact mul_nonneg (hμ.1 x) (by positivity)
    _ = _ := by rw [← sum_mul, hμ.2.1, one_mul]

end PolylogExtractors.Lift

end

/-! ## Walsh correlation with the slope assumption on just one input -/

section

namespace PolylogExtractors

open Lift Lift.Two

theorem Proofs.oneSlope : OneSlope := by
  obtain ⟨A,hA,rep⟩ := Solo.repeat_one
  refine ⟨Solo.cost A, by unfold Solo.cost; positivity, ?_⟩
  intro X Y _ _ m h L α D s μ ν a b F hL hα hu hD hs hh hμ hν ha hb hf H hm
  have hp1 : 1 ≤ h := by exact_mod_cast hs.trans hh
  obtain ⟨p,hp,he,hpα,atom⟩ := rep m L α hL (Lift.label_limit hμ ha) hα hu
  obtain ⟨G,hg,ht⟩ := truncated (p := p) (a := h+2) hμ hν hD hs
    (hh.trans (Nat.cast_le.mpr (by omega))) H
  have h1 : WalshApproximation μ (many p ν) (table p G F) (15*D) (↑(p*(h+2) : ℕ) : ℝ) := ht
  have h2 : score μ (many p ν) a (label p b) (table p G F) ≤ (1/(2:ℝ)^(h+2))^p := by
    rw [div_pow, one_pow, ← pow_mul, mul_comm (h+2)]
    exact Solo.apply_surplus (Nat.mul_pos hp (by omega)) (by linarith) (Solo.room hpα hα hp1 hm)
      hμ (law p hν) ha (atom hν hb) (bounded hf) h1
  refine (Lift.Two.reverse hp he hμ hν hf hg (by positivity) h2).trans ?_
  rw [pow_add]
  have := (show (0:ℝ) < 2^h by positivity)
  field_simp
  linarith

end PolylogExtractors

end
