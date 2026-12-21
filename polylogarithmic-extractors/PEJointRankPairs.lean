module

public import PEJointRankTail
public import WMultiLift
public import WMultiProduct
import PEOneSlopeEnd
import WGHash
import WGLeaves
import WMultiMoments
import WMultiRank
import WMultiSuccess
import WProductLaw
import WVote

public section
noncomputable section

/-! # Majority at the supplied level of accuracy -/

section

open Classical Finset WalshRank
namespace PolylogExtractors.Lift.Weighted

theorem amplify {n z q ρ : ℕ} {f : Table n}
    (hz : 4 ≤ z) (hq : z ≤ q) (h : LevelTest f ρ z) :
    PRank f (2^(32*(ρ+1)*q)) (1/(2:ℝ)^q) := by
  obtain ⟨s,hs,hu⟩ := budget hz hq
  obtain ⟨hf,Ω,inst,p,M,hp,h1,hM,he⟩ := h
  refine ⟨Fin (2*s) → Ω, inferInstance, fun a => ∏ i, p (a i),
    fun a => vote fun i => M (a i), fun a => prod_nonneg fun i _ => hp _, ?_, ?_, ?_⟩
  · rw [← Fintype.sum_pow, h1, one_pow]
  · intro a
    exact (vote_rank (r := 2^((ρ+1)*z)) (fun i => M (a i)) Nat.one_le_two_pow (fun i => hM _)).trans
      (rank_charge ρ hz hu)
  intro x y
  let bad (w : Ω) := M w x y ≠ (f x y : ℂ)
  have hb : (∑ w, @ite ℝ (bad w) (Classical.propDecidable _) (p w) 0) ≤ 1/(2:ℝ)^z := by
    suffices h : (∑ w, if bad w then p w else 0) ≤ 1/(2:ℝ)^z by
      refine le_trans ?_ h
      exact sum_le_sum fun w _ => by by_cases hw : bad w <;> simp only [hw, ↓reduceIte, le_refl]
    simpa only [bad, ite_not] using he x y
  refine le_trans ?_ (tail hp h1 bad hb hs)
  refine sum_le_sum fun a _ => ?_
  have heq : @Finset.filter (Fin (2*s)) (fun i => bad (a i))
      (fun _ => Classical.propDecidable _) univ = (univ.filter fun i => bad (a i)) := by
    ext i
    simp only [mem_filter]
  rw [heq]
  by_cases h : s ≤ (univ.filter fun i => bad (a i)).card
  · rw [ite_eq_left h]
    split
    · exact prod_nonneg fun i _ => hp _
    · exact le_rfl
  · have correct := vote_correct (fun i => M (a i)) x y _ (hf x y)
      (Nat.mul_lt_mul_of_pos_left (lt_of_not_ge h) (by decide : 0 < 2))
    simp only [h, ↓reduceIte, correct, le_refl]

end PolylogExtractors.Lift.Weighted

end

/-! ## Independent approximations starting at precision P -/

section

open Classical Finset WalshRank WalshRank.Product
namespace PolylogExtractors.Lift.Weighted

theorem levels {n z P ρ : ℕ} (R : ℕ) {f : Table n}
    (hz : 4 ≤ z) (ha : z ≤ P) (h : LevelTest f ρ z) :
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (M : Ω → Level R → CM n),
      (∀ w, 0 ≤ p w) ∧ (∑ w, p w) = 1 ∧
      (∀ w j, (M w j).rank ≤ 2^(64*(ρ+1)*(P+j.val))) ∧
      ∀ x y j, (∑ w, if M w j x y = (f x y : ℂ) then 0 else p w)
        ≤ ((2:ℝ)^(2*(j.val+1)))⁻¹ := by
  have hl (j : Level R) := Weighted.amplify (q := 2*(P+j.val)) hz (by omega) h
  unfold PRank PRankOn at hl
  choose Ω inst p M hnn hmass hM he using hl
  refine ⟨(∀ j, Ω j), inferInstance, (fun w => ∏ j, p j (w j)),
    (fun w j => M j (w j)), ?_, ?_, ?_, ?_⟩
  · exact fun w => prod_nonneg fun j _ => hnn j _
  · rw [← Fintype.prod_sum p]
    simp [hmass]
  · intro w j
    rw [show 64*(ρ+1)*(P+j.val) = 32*(ρ+1)*(2*(P+j.val)) by ring]
    exact hM _ _
  intro x y j
  refine (product_rejection p hmass j (fun a => M j a x y = (f x y : ℂ))).le.trans
    ((he j x y).trans ?_)
  rw [← one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))

end PolylogExtractors.Lift.Weighted

end

/-! ## Rank of the truncated product at a common level cost -/

section

open Classical Finset WalshRank WalshRank.Product
namespace PolylogExtractors.Lift.Weighted

theorem estimate_price {n p k B P : ℕ} (M : Fin p → Level (p+k) → CM n)
    (hM : ∀ i j, (M i j).rank ≤ 2^(B*(P+j.val))) :
    (estimate M).rank ≤ 2^((p+k+p)+(B*(p*P + (p+k)) + p)) := by
  let term (j : Fin p → Level (p+k)) : CM n := Matrix.of fun x y => ∏ i, delta (M i) (j i) x y
  let H := B*(p*P + (p+k)) + p
  have hb (j : Fin p → Level (p+k)) (hj : j ∈ bins (Fin p) (p+k)) :
      (term j).rank ≤ 2^H := by
    have hs : ∑ i, (j i).val ≤ p+k := (mem_filter.mp hj).2
    calc
      _ ≤ ∏ i, (delta (M i) (j i)).rank := rank_entrywise_prod_le _ _
      _ ≤ ∏ i, 2^(B*(P+(j i).val)+1) :=
        prod_le_prod fun i _ => step _ (hM i) _
      _ ≤ _ := by
        rw [prod_pow_eq_pow_sum, sum_add_distrib, ← mul_sum, sum_add_distrib]
        simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        exact Nat.pow_le_pow_right (by decide)
          (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left hs _)) _)
  have hcard : (bins (Fin p) (p+k)).card ≤ 2^(p+k+p) := by
    exact_mod_cast Truncate.level_count p (p+k)
  change (∑ j ∈ bins (Fin p) (p+k), term j).rank ≤ _
  calc
    _ ≤ ∑ j ∈ bins (Fin p) (p+k), (term j).rank := rank_sum_le _ _
    _ ≤ ∑ _j ∈ bins (Fin p) (p+k), 2^H := sum_le_sum hb
    _ = (bins (Fin p) (p+k)).card * 2^H := by rw [sum_const, Nat.nsmul_eq_mul]
    _ ≤ 2^(p+k+p)*2^H := Nat.mul_le_mul_right _ hcard
    _ = _ := by rw [← pow_add]

end PolylogExtractors.Lift.Weighted

end

/-! ## Multiplying separate predictors with a common error budget -/

section

open Classical Finset WalshRank WalshRank.Product
namespace PolylogExtractors.Lift.Weighted

theorem adapt {n p k R P B : ℕ} (g : Fin p → Table n)
    (hc : (p+k+p)+(B*(p*P + (p+k)) + p) ≤ R)
    (ht : ∀ i, ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ) (M : Ω → Level (p+k) → CM n),
      (∀ w, 0 ≤ μ w) ∧ (∑ w, μ w) = 1 ∧
      (∀ w j, (M w j).rank ≤ 2^(B*(P+j.val))) ∧
      ∀ x y j, (∑ w, if M w j x y = (g i x y : ℂ) then 0 else μ w)
        ≤ ((2:ℝ)^(2*(j.val+1)))⁻¹) :
    PRank (fun x y => ∏ i, g i x y) (2^R) (1/(2:ℝ)^k) := by
  choose Ω inst μ M hm hs hM he using ht
  let : DecidableEq (Fin p) := Classical.typeDecidableEq _
  refine ⟨(∀ i, Ω i), inferInstance, fun w => ∏ i, μ i (w i),
    fun w => estimate (fun i => M i (w i)), ?_, ?_, ?_, ?_⟩
  · exact fun w => prod_nonneg fun i _ => hm i _
  · rw [← Fintype.prod_sum μ]
    simp [hs]
  · intro w
    exact (estimate_price _ (fun i j => hM i (w i) j)).trans
      (Nat.pow_le_pow_right (by decide) hc)
  intro x y
  let J := fun i (w : Ω i) => lastFailure (R := p+k) fun j => M i w j x y ≠ (g i x y : ℂ)
  have tilt (i : Fin p) : (∑ w, μ i w * (2:ℝ)^(J i w)) ≤ 2 := by
    apply failure_moment _ (hm i) (hs i) _ _ (level_sum (p+k))
    intro j
    refine le_trans ?_ (he i x y j)
    refine sum_le_sum fun w _ => ?_
    by_cases h : M i w j x y = (g i x y : ℂ) <;> simp [h]
  rw [one_div]
  have high := over_budget μ hm J tilt k
  rw [Fintype.card_fin] at high
  refine le_trans ?_ high
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases h : p+k < ∑ i, J i (w i)
  · rw [ite_eq_left h]
    split
    · exact prod_nonneg fun i _ => hm i _
    · exact le_rfl
  · have good := estimate_correct (fun i => M i (w i)) g x y (le_of_not_gt h)
    rw [ite_eq_right h, ite_eq_left good]

end PolylogExtractors.Lift.Weighted

end

/-! ## Multiplying the observation signs with a common error budget -/

section

open Classical Finset WalshRank WalshRank.Product
namespace PolylogExtractors.Lift.Weighted

theorem pointwise {n ρ P T k : ℕ} {F : Table n}
    (hf : ProductTest F ρ P T) (hP : 1 ≤ P) (h : T*P ≤ k) :
    PRankOn F (2^(196*(ρ+1)*k)) (1/(2:ℝ)^k) := by
  obtain ⟨p,hp,g,hg,eq⟩ := hf
  have hi := (Nat.mul_le_mul_right P hp).trans h
  have hk := (Nat.le_mul_of_pos_right p hP).trans hi
  rw [show F = fun x y => ∏ i, g i x y from funext fun x => funext (eq x)]
  exact adapt g (charge ρ hk hi) fun i =>
    (hg i).elim fun _ t => levels (p+k) t.1 t.2.1 t.2.2

end PolylogExtractors.Lift.Weighted

end

/-! ## From pointwise probabilistic rank to a profile for every product law -/

section

open Classical Finset

namespace PolylogExtractors.Lift

private theorem average_bound {Ω Z : Type} [Fintype Ω] [Fintype Z]
    (p : Ω → ℝ) {q : Z → ℝ} (hq : Source q 0) (f : Ω → Z → ℝ) {ε : ℝ}
    (h : ∀ z, (∑ i, p i * f i z) ≤ ε) :
    (∑ i, p i * ∑ z, q z * f i z) ≤ ε := by
  calc
    _ = ∑ z, q z * ∑ i, p i * f i z := by
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
    _ ≤ ∑ z, q z * ε := sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (hq.1 z)
    _ = ε := by rw [← sum_mul, hq.2.1, one_mul]

variable {X Y : Type} [Fintype X] [Fintype Y] {F : X → Y → ℝ}

/-- Choose one sample for the whole product law. Its error mass is at most
the mean over the random matrices. -/
theorem fix_sample {H R : ℕ}
    (h : WalshRank.PRankOn F (2^R) (1/(2:ℝ)^H)) : Fits F H R := by
  intro μ ν hμ hν
  obtain ⟨Ω, inst, p, M, hp, hs, hM, he⟩ := h
  let miss (i : Ω) (x : X) (y : Y) : ℝ := if M i x y = (F x y : ℂ) then 0 else 1
  let mass (i : Ω) := ∑ x, μ x * ∑ y, ν y * miss i x y
  have hΩ := nonempty_of_sum_ne_zero (hs.trans_ne one_ne_zero)
  obtain ⟨i, _, hi⟩ := exists_min_image univ mass hΩ
  refine ⟨M i, hM i, ?_⟩
  calc
    mass i = ∑ j, p j * mass i := by rw [← sum_mul, hs, one_mul]
    _ ≤ ∑ j, p j * mass j :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hi j hj) (hp j)
    _ ≤ 1/(2:ℝ)^H := by
      refine average_bound p hμ (fun j x => ∑ y, ν y * miss j x y) fun x => ?_
      refine average_bound p hν (fun j => miss j x) fun y => ?_
      simpa only [miss, mul_ite, mul_zero, mul_one] using he x y

-- Embed both domains into words of a common length. A one-by-one grid
-- gives the original sign after restriction to the two images.
private theorem one_copy [Nonempty X] [Nonempty Y] {H L : ℕ}
    (hH : 1 ≤ H) (hF : Test F L) :
    WalshRank.PRankOn F (2^(1024*(L+1)*H)) (1/(2:ℝ)^H) := by
  let n := max (Fintype.card X) (Fintype.card Y)
  have size : n ≤ Fintype.card (Word n) := by
    rw [show Fintype.card (Word n) = 2^n by simp [Word, ZMod.card]]
    exact Nat.lt_two_pow_self.le
  obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le ((le_max_left _ _).trans size)
  obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le ((le_max_right _ _).trans size)
  obtain ⟨Ω, inst, p, M, hp, hs, hM, he⟩ :=
    (WalshRank.Product.grid_lift (n := n) (p := 1) (r := 2^L) F hF.1
      (Nat.one_le_pow _ _ (by decide)) hF.2 WalshRank.Product.product_rank
      (fun z _ => Function.invFun a z) (fun z _ => Function.invFun b z)).2 H
  refine ⟨Ω, inst, p, fun i => (M i).submatrix a b, hp, hs, ?_, ?_⟩
  · intro i
    refine ((M i).rank_submatrix_le a b).trans ((hM i).trans ?_)
    rw [← pow_succ', ← pow_mul, mul_comm 1024, mul_assoc (L+1)]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
  intro x y
  simpa only [Matrix.submatrix_apply, Fin.prod_univ_one, Function.leftInverse_invFun a.injective x,
    Function.leftInverse_invFun b.injective y, one_div] using! he (a x) (b y)

/-- A sign test pays a linear log rank cost at every positive precision. -/
theorem low {h L : ℕ} (hh : 1 ≤ h) (hF : Test F L) :
    Profile F h (1024*(L+1)) := by
  constructor
  · intro x y
    rcases hF.1 x y with e | e <;> simp [e]
  intro H hH μ ν hμ hν
  have : Nonempty X := (nonempty_of_sum_ne_zero (hμ.2.1.trans_ne one_ne_zero)).to_type
  have : Nonempty Y := (nonempty_of_sum_ne_zero (hν.2.1.trans_ne one_ne_zero)).to_type
  exact fix_sample (one_copy (hh.trans hH) hF) μ ν hμ hν

end PolylogExtractors.Lift

end

/-! ## Observation products fit every input law -/

section

open Classical Finset
namespace PolylogExtractors

variable {n ρ P T h : ℕ} {F : Word n → Word n → ℝ}

theorem ProductTest.unit (hf : ProductTest F ρ P T) (x y : Word n) :
    |F x y| = 1 := by
  obtain ⟨p,_,f,hw,he⟩ := hf
  rw [he, abs_prod]
  refine prod_eq_one fun i _ => ?_
  obtain ⟨_,_,_,hs,_⟩ := hw i
  rcases hs x y with e | e <;> simp [e]

theorem ProductTest.profile (hf : ProductTest F ρ P T) (hP : 1 ≤ P) (hh : T*P ≤ h) :
    Lift.Profile F h (196*(ρ+1)) := by
  refine ⟨fun x y => (hf.unit x y).le, fun k hk => ?_⟩
  exact Lift.fix_sample (Lift.Weighted.pointwise hf hP (hh.trans hk))

end PolylogExtractors

end

/-! ## Approximate a single unequal pair by hashing its two labels -/

section

open Classical Finset WalshRank
namespace PolylogExtractors.Lift.Weighted
open Compression

theorem unequal {n : ℕ} (u v : Word n → Word n) (j : ℕ) :
    PRank (fun x y => ind (u x ≠ v y)) (2^(2*(4+j))) (((2:ℝ)^(2*(j+1)))⁻¹) := by
  obtain ⟨Ω,I,p,A,hp,h1,hA,he⟩ :=
    Gates.hash_leaf n (2*j+1) 0 1 _ (by omega) le_rfl (Gates.equality_leaf n _ u v)
  let K : CM n := Matrix.of fun _ _ => 1
  let B (w : Ω) := (2⁻¹ : ℂ) • (K + A w)
  refine ⟨Ω,I,p,B,hp,h1,?_,?_⟩
  · intro w
    have h : (B w).rank = (K + A w).rank :=
      Matrix.rank_smul_of_mem_nonZeroDivisors _
        (mem_nonZeroDivisors_of_ne_zero (by norm_num : (2⁻¹ : ℂ) ≠ 0))
    rw [h,show 2*(4+j) = (2*j+1+2*0+6)+1 by omega, pow_succ',two_mul]
    exact (rank_add_le _ _).trans
      (Nat.add_le_add ((rank_const_le 1).trans Nat.one_le_two_pow) (hA w))
  intro x y
  refine le_trans ?_ ((he x y).trans (inv_anti₀ (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega))))
  refine sum_le_sum fun w _ => ?_
  split
  · split
    · exact le_rfl
    · exact hp _
  next h =>
    split
    next ha =>
      apply False.elim ∘ h
      simp only [B, Matrix.smul_apply, Matrix.add_apply, K, Matrix.of_apply, ha, smul_eq_mul]
      by_cases ht : u x = v y <;> norm_num [ind, Gates.phase, ht]
    · exact le_rfl

end PolylogExtractors.Lift.Weighted

end

/-! ## Independent levels for a pair of labels -/

section

open Classical Finset WalshRank WalshRank.Product
namespace PolylogExtractors.Lift.Weighted

open Compression

theorem pairs {n : ℕ} (R : ℕ) (u v : Word n → Word n) :
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (M : Ω → Level R → CM n),
      (∀ w, 0 ≤ p w) ∧ (∑ w, p w) = 1 ∧
      (∀ w j, (M w j).rank ≤ 2^(2*(4+j.val))) ∧
      ∀ x y j, (∑ w, if M w j x y = (ind (u x ≠ v y) : ℂ) then 0 else p w)
        ≤ ((2:ℝ)^(2*(j.val+1)))⁻¹ := by
  have hl (j : Level R) := unequal u v j.val
  unfold PRank PRankOn at hl
  choose Ω inst p M hnn hmass hM he using hl
  refine ⟨(∀ j, Ω j), inferInstance, (fun w => ∏ j, p j (w j)),
    (fun w j => M j (w j)), ?_, ?_,fun w j => hM j (w j), ?_⟩
  · exact fun w => prod_nonneg fun j _ => hnn j _
  · rw [← Fintype.prod_sum p]
    simp [hmass]
  intro x y j
  exact (product_rejection p hmass j (fun a => M j a x y = (ind (u x ≠ v y) : ℂ))).le.trans
    (he j x y)

end PolylogExtractors.Lift.Weighted

end
