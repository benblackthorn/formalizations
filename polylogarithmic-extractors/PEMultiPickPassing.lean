module

public import PEMultiPickChain

public section
noncomputable section

/-! # Expanding an overlap between two passing paths -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify

variable {I X : Type} [Fintype X] [DecidableEq I] {S T : Finset I} {z D : I → X → ℝ}
  {p q : X → ℝ} {μ C ρ : ℝ}

/-- The overlap contributes a constant term and a centered term. -/
@[expose] def overlap (ρ : ℝ) (S T : Finset I) (i : I) : ℝ :=
  if i ∈ S ∩ T then ρ else 0

@[expose] def pairCost (ρ : ℝ) (S T : Finset I) (d : I → ℝ) :=
  ∏ i ∈ S ∪ T, (overlap ρ S T i + d i)

omit [DecidableEq I] [Fintype X] in
theorem center_relation {d : ℕ} (hm : μ < 1) (B : Finset (Word d)) (y : Word d) :
    markCenter μ B y ^ 2 = μ/(1-μ) + (μ/(1-μ)-1) * markCenter μ B y := by
  by_cases hy : y ∈ B
  · rw [markCenter_hit hm hy]
    ring
  rw [markCenter_miss hy]
  ring

theorem covered.pair (h : covered p q z D (S ∪ T) C)
    (lo : 0 ≤ ρ) (hi : ρ ≤ 1)
    (square : ∀ i x, z i x ^ 2 = ρ + (ρ-1)*z i x) :
    |∑ x, p x * (∏ i ∈ S, z i x) * ∏ i ∈ T, z i x| ≤
      C * ∑ x, q x * pairCost ρ S T (fun i => D i x) := by
  let b (i : I) := if i ∈ S ∩ T then ρ-1 else 1
  have ha (i : I) : 0 ≤ overlap ρ S T i := ite_nonneg lo le_rfl
  have hb (i : I) : |b i| ≤ 1 := by
    unfold b
    split
    · rw [abs_le]
      constructor <;> linarith
    simp
  have e (x : X) : (∏ i ∈ S, z i x) * (∏ i ∈ T, z i x) =
      ∏ i ∈ S ∪ T, (overlap ρ S T i + b i * z i x) := by
    have sub : S ∩ T ⊆ S ∪ T := inter_subset_left.trans subset_union_left
    have eq := prod_ite_mem (S ∪ T) (S ∩ T) (fun i => z i x)
    rw [inter_eq_right.mpr sub] at eq
    rw [← prod_union_inter,← eq,← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases hm : i ∈ S ∩ T
    · rw [overlap,ite_eq_left hm,ite_eq_left hm,← sq,square]
      simp only [b,hm,↓reduceIte]
    simp only [overlap,b,hm,↓reduceIte,one_mul,zero_add,mul_one]
  simp only [mul_assoc (p _),e]
  exact h.product _ _ ha hb

end PolylogExtractors.Mosaic.Joint

end

/-! ## Summing the pointwise cost over the two paths -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I : Type} [Fintype I] [DecidableEq I] {ρ μ : ℝ} {d : I → ℝ}

private theorem pair_sum (S : Finset I) (ρ : ℝ) (d : I → ℝ) :
    ∑ T : Finset I, pairCost ρ S T d =
      ∏ i, if i ∈ S then ρ + d i + d i else d i + 1 := by
  let f := fun i => if i ∈ S then ρ + d i else d i
  let g := fun i => if i ∈ S then d i else 1
  have eq (T : Finset I) : pairCost ρ S T d = ∏ i, if i ∈ T then f i else g i := by
    have h := prod_ite_mem univ (S ∪ T) (fun i => overlap ρ S T i + d i)
    rw [univ_inter] at h
    rw [pairCost,← h]
    refine prod_congr rfl fun i _ => ?_
    by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;> simp [hs,ht,f,g,overlap]
  simp_rw [eq]
  rw [Amplify.sum_choices f g]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S <;> simp [f,g,hi]

theorem all_pairs (ρ : ℝ) (d : I → ℝ) :
    (∑ S : Finset I, ∑ T : Finset I, pairCost ρ S T d) = ∏ i, (1 + ρ + 3*d i) := by
  simp_rw [pair_sum]
  rw [Amplify.sum_choices (fun i => ρ + d i + d i) (fun i => d i + 1)]
  exact prod_congr rfl fun _ _ => by ring

omit [Fintype I] in
theorem pair_nonneg (h : 0 ≤ ρ) (hd : ∀ i, 0 ≤ d i) (S T : Finset I) :
    0 ≤ pairCost ρ S T d :=
  prod_nonneg fun i _ => add_nonneg (ite_nonneg h le_rfl) (hd i)

theorem pairs_bound (A : Finset (Finset I)) (h : 0 ≤ ρ) (hd : ∀ i, 0 ≤ d i) :
    (∑ S ∈ A, ∑ T ∈ A, pairCost ρ S T d) ≤ ∏ i, (1 + ρ + 3*d i) := by
  rw [← all_pairs]
  calc
    _ ≤ ∑ S ∈ A, ∑ T : Finset I, pairCost ρ S T d :=
      sum_le_sum fun S _ =>
        sum_le_sum_of_subset_of_nonneg (subset_univ A) fun T _ _ => pair_nonneg h hd S T
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ A) fun S _ _ =>
      sum_nonneg fun T _ => pair_nonneg h hd S T

omit [DecidableEq I] in
theorem pairs_normalize (hm : 0 < μ) (h₁ : μ < 1)
    (hd : ∀ i, 0 ≤ d i) (hs : 6 * ∑ i, d i ≤ 1) :
    ((1-μ)^Fintype.card I)^2 * (∏ i, (1 + μ/(1-μ) + 3*d i)) ≤
      2 * (1-μ)^Fintype.card I := by
  have pos := sub_pos.mpr h₁
  have he : (1-μ) * (1 + μ/(1-μ)) = 1 := by
    rw [mul_add,mul_one,mul_div_cancel₀ _ pos.ne',sub_add_cancel]
  have ht : ∀ i, (1-μ) * (1 + μ/(1-μ) + 3*d i) ≤ Real.exp (3*d i) := by
    intro i
    rw [mul_add,he,add_comm]
    exact (add_le_add (mul_le_of_le_one_left (mul_nonneg (by norm_num) (hd i))
      (sub_le_self _ hm.le)) le_rfl).trans (Real.add_one_le_exp _)
  have upper : ∏ i, Real.exp (3*d i) ≤ 2 := by
    rw [← Real.exp_sum,← mul_sum,← Real.le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)]
    linarith only [hs,Real.log_two_gt_d9]
  have key : (1-μ)^Fintype.card I * (∏ i, (1 + μ/(1-μ) + 3*d i)) ≤ 2 := by
    have eq : (∏ _i : I, (1-μ)) = (1-μ)^Fintype.card I := by rw [prod_const,card_univ]
    rw [← eq,← prod_mul_distrib]
    refine (prod_le_prod₀ ?_ (fun i _ => ht i)).trans upper
    intro i _
    have := hd i
    positivity
  rw [sq,mul_assoc,mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left key (by positivity)

end PolylogExtractors.Mosaic.Joint

end

/-! ## A second moment with input-dependent penalties -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify

variable {I X : Type} [Fintype I] [DecidableEq I] [Fintype X] {p q : X → ℝ}
  {z D : I → X → ℝ} {μ C : ℝ}

/-- The two paths can use arbitrary shared exclusions. Only their actual
intersection has to satisfy the active-set comparison. -/
theorem score_bound {t : ℕ} (good : X → Finset I → Prop)
    (hq : Source q 0) (hc : 0 ≤ C) (hm : 0 < μ) (h₁ : μ ≤ 1/2)
    (hd : ∀ i x, 0 ≤ D i x) (hs : ∀ x, 6 * ∑ i, D i x ≤ 1)
    (square : ∀ i x, z i x ^ 2 = μ/(1-μ) + (μ/(1-μ)-1)*z i x)
    (test : ∀ S T : Finset I, S.card ≤ t → T.card ≤ t →
      covered (fun x => if good x S ∧ good x T then p x else 0) q z D (S ∪ T) C) :
    ∑ x, p x * score good z t μ x ^ 2 ≤ C * (2 * (1-μ)^Fintype.card I) := by
  let A := (univ : Finset (Finset I)).filter (fun S => S.card ≤ t)
  let ρ := μ/(1-μ)
  let r := (1-μ)^Fintype.card I
  let cost (x : X) (S T : Finset I) := pairCost ρ S T (fun i => D i x)
  let cross (S T : Finset I) (x : X) := p x * term good z S x * term good z T x
  have low : 0 ≤ ρ := div_nonneg hm.le (by linarith)
  have high : ρ ≤ 1 := (div_le_one₀ (by linarith : 0 < 1-μ)).mpr (by linarith)
  have pair (S : Finset I) (hS : S ∈ A) (T : Finset I) (hT : T ∈ A) :
      (∑ x, cross S T x) ≤ C * ∑ x, q x * cost x S T := by
    have h := (test S T (mem_filter.mp hS).2 (mem_filter.mp hT).2).pair low high square
    refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h)
    refine sum_congr rfl fun x _ => ?_
    by_cases h₁ : good x S <;> by_cases h₂ : good x T <;> simp [cross,term,h₁,h₂]
  have eq : (∑ x, p x * score good z t μ x ^ 2) =
      r^2 * ∑ S ∈ A, ∑ T ∈ A, ∑ x, cross S T x := by
    rw [sum_comm_cycle,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [score,cross,← mul_sum,← sum_mul,r,A]
    ring
  rw [eq]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun S hS =>
    sum_le_sum (pair S hS))) (sq_nonneg r)).trans ?_
  simp only [← mul_sum]
  rw [sum_comm_cycle]
  have bound (x : X) : r^2 * (∑ S ∈ A, ∑ T ∈ A, cost x S T) ≤ 2*r :=
    (mul_le_mul_of_nonneg_left (pairs_bound A low (fun i => hd i x)) (sq_nonneg r)).trans
      (pairs_normalize hm (by linarith) (fun i => hd i x) (hs x))
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [mul_sum]
  calc
    _ ≤ ∑ x, q x * (2*r) := by
      refine sum_le_sum fun x _ => ?_
      simp only [← mul_sum]
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (bound x) (hq.1 x)
    _ = _ := by rw [← sum_mul,hq.2.1,one_mul]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Passing both paths on the event of distinct label sums -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify

variable {κ I X Y A : Type} [LinearOrder κ] [Fintype κ] [Fintype X] [Fintype Y]
  [LinearOrder I] [Fintype I] [Fintype A] [AddCommGroup A]
  {e f l d k n : ℕ} {p : X → ℝ} {q : Y → ℝ} {P Q : Finset κ}
  {mul : Word f → Word f → Word f} {c : Word (e/2) → Word e → Word f}
  {π : Word f →ₗ[ZMod 2] Word d} {μ : ℝ}
  {tag : κ → Word (e/2)} {a : X → κ → Site e f l} {b : Y → κ → Site e f l}
  {F : X → I → A} {L : Y → I → A} {B : κ → Finset (Word d)} {D : κ → X × Y → ℝ}

/-- No change of law on passing or on the distinct-sums event. -/
theorem pair_envelope (hc : MaskTagCorrelation l mul c) (onto : Function.Surjective π)
    (he : e ≤ 2*f*l) (room : Fintype.card κ + 1 ≤ 2^(e/2)) (wide : 318*(k:ℝ) ≤ tagSlack*e)
    (hk : IndexRange n k) (hd : d ≤ 3*k) (hμ : 0 < μ) (hm : μ ≤ 1/2)
    (rate : (2:ℝ)^k * μ ≤ k) (hb : ∀ i, ((B i).card : ℝ) = μ * 2^d)
    (hp : Source p 0) (hq : Source q 0)
    (low : ∀ i z, ((radix k)⁻¹)^30 ≤ D i z)
    (hit : ∀ z : X × Y, Function.Injective (F z.1 + L z.2) → ∀ i j, i ≠ j → tag i = tag j →
      (a z.1 i).1 + (b z.2 i).1 = (a z.1 j).1 + (b z.2 j).1 → (radix k)⁻¹ ≤ D i z)
    (hP : Set.InjOn tag ↑P) (hQ : Set.InjOn tag ↑Q) :
    covered (paired p q a b F L P Q) (both p q)
      (fun i z => markCenter μ (B i) (read mul c π tag a b i z))
      D (P ∪ Q) (3 * Fintype.card (I → I)) := by
  intro H sub
  rcases H.eq_empty_or_nonempty with rfl|ne
  · have law := both_source hp hq
    have hn : 1 ≤ (Fintype.card (I → I) : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty (I → I) from ⟨id⟩)
    refine empty_charge law ?_ ?_ hn _ D
    · intro z
      unfold paired sectionWeight
      exact ite_nonneg (law.1 z) le_rfl
    intro z
    unfold paired sectionWeight
    split
    · exact le_rfl
    exact law.1 z
  obtain ⟨G,path,inc,half⟩ := half_path sub
  rcases path with path|path
  · exact chain hc onto he room wide hk hd hμ hm rate hb hp hq low hit hP hQ ne sub path inc half
  have eq : paired p q a b F L P Q = paired p q a b F L Q P := by
    have symm {Z : Type} [Fintype Z] (t : Z → Finset κ → κ → Prop) :
        crossing t P Q = crossing t Q P := by
      ext z
      simp [crossing,and_comm]
    unfold paired
    rw [symm,symm (cellChecks q b)]
  rw [eq]
  exact chain hc onto he room wide hk hd hμ hm rate hb hp hq low hit hQ hP ne
    (sub.trans (union_comm P Q).subset) path inc half

@[expose] def admissible (p : X → ℝ) (q : Y → ℝ) (a : X → κ → Site e f l)
    (b : Y → κ → Site e f l) (tag : κ → Word (e/2)) (short : Finset κ → Prop)
    (z : X × Y) (P : Finset κ) :=
  short P ∧ Set.InjOn tag ↑P ∧ traceOK (cellChecks p a) z.1 P ∧ traceOK (cellChecks q b) z.2 P

@[expose] def distinctLaw (p : X → ℝ) (q : Y → ℝ) (F : X → I → A) (L : Y → I → A)
    (z : X × Y) :=
  if Function.Injective (F z.1 + L z.2) then both p q z else 0

end PolylogExtractors.Mosaic.Joint

end

/-! ## The repeated-row estimate for fixed shifts -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify

variable {κ I X Y A : Type} [LinearOrder κ] [Fintype κ] [Fintype X] [Fintype Y]
  [LinearOrder I] [Fintype I] [Fintype A] [AddCommGroup A]
  {e f l d k n : ℕ} {p : X → ℝ} {q : Y → ℝ}
  {mul : Word f → Word f → Word f} {c : Word (e/2) → Word e → Word f}
  {π : Word f →ₗ[ZMod 2] Word d} {μ : ℝ}
  {tag : κ → Word (e/2)} {a : X → κ → Site e f l} {b : Y → κ → Site e f l}
  {F : X → I → A} {L : Y → I → A} {B : κ → Finset (Word d)} {D : κ → X × Y → ℝ}

@[expose] def fixedScore (mul : Word f → Word f → Word f)
    (c : Word (e/2) → Word e → Word f) (π : Word f →ₗ[ZMod 2] Word d)
    (p : X → ℝ) (q : Y → ℝ) (a : X → κ → Site e f l) (b : Y → κ → Site e f l)
    (tag : κ → Word (e/2)) (B : κ → Finset (Word d)) (short : Finset κ → Prop)
    (μ : ℝ) :=
  score (admissible p q a b tag short)
    (fun i z => markCenter μ (B i) (read mul c π tag a b i z)) (Fintype.card κ) μ

theorem fixed_bound (hc : MaskTagCorrelation l mul c) (onto : Function.Surjective π)
    (he : e ≤ 2*f*l) (room : Fintype.card κ + 1 ≤ 2^(e/2)) (wide : 318*(k:ℝ) ≤ tagSlack*e)
    (hk : IndexRange n k) (hd : d ≤ 3*k) (hμ : 0 < μ) (hm : μ ≤ 1/2)
    (rate : (2:ℝ)^k * μ ≤ k) (hb : ∀ i, ((B i).card : ℝ) = μ * 2^d)
    (hp : Source p 0) (hq : Source q 0)
    (low : ∀ i z, ((radix k)⁻¹)^30 ≤ D i z)
    (hit : ∀ z : X × Y, Function.Injective (F z.1 + L z.2) → ∀ i j, i ≠ j → tag i = tag j →
      (a z.1 i).1 + (b z.2 i).1 = (a z.1 j).1 + (b z.2 j).1 → (radix k)⁻¹ ≤ D i z)
    (small : ∀ z, 6 * ∑ i, D i z ≤ 1) (short : Finset κ → Prop) :
    ∑ z, distinctLaw p q F L z * fixedScore mul c π p q a b tag B short μ z ^ 2 ≤
      3 * Fintype.card (I → I) * (2 * (1-μ)^Fintype.card κ) := by
  have law := both_source hp hq
  have ha := zero_lt_two.trans_le (radix_large hk)
  have hd' (i : κ) (z : X × Y) := (by positivity : 0 ≤ ((radix k)⁻¹)^30).trans (low i z)
  refine score_bound _ law (by positivity) hμ hm hd' small
    (fun i z => center_relation (by linarith) _ _) ?_
  intro P Q _ _
  by_cases h : (short P ∧ Set.InjOn tag ↑P) ∧ (short Q ∧ Set.InjOn tag ↑Q)
  · have eq : (fun z => if admissible p q a b tag short z P ∧
        admissible p q a b tag short z Q then distinctLaw p q F L z else 0) =
        paired p q a b F L P Q := by
      funext z
      simp only [admissible,h.1.1,h.1.2,h.2.1,h.2.2,true_and,distinctLaw,both,paired,
        sectionWeight,crossing,mem_filter,mem_univ,ite_and]
      split_ifs <;> rfl
    rw [eq]
    exact pair_envelope hc onto he room wide hk hd hμ hm rate hb hp hq low hit h.1.2 h.2.2
  have never (z : X × Y) : ¬ (admissible p q a b tag short z P ∧
      admissible p q a b tag short z Q) :=
    fun h' => h ⟨⟨h'.1.1,h'.1.2.1⟩,⟨h'.2.1,h'.2.2.1⟩⟩
  intro U _
  simp only [never,↓reduceIte,zero_mul,sum_const_zero,abs_zero]
  exact mul_nonneg (by positivity) (sum_nonneg fun z _ =>
    mul_nonneg (law.1 z) (prod_nonneg fun i _ => hd' i z))

end PolylogExtractors.Mosaic.Joint

end

/-! ## The score integrated over the two retained bundle vectors -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower
local notation "𝔽" => ZMod 2

variable {R I X Y : Type} [LinearOrder R] [Fintype R] [LinearOrder I] [Fintype I]
  [Fintype X] [Fintype Y] {j e f l d n : ℕ} {p : X → ℝ} {q : Y → ℝ}
  {mul : Word f → Word f → Word f} {c : Word (e/2) → Word e → Word f}
  {π : Word f →ₗ[𝔽] Word d} {μ : ℝ} {P : FoldLayout j e f l}
  {tag : GridIndex (deg j) ↪ Word (e/2)}
  {word : R → I} {row : R → Cuts.State (deg j)}

abbrev BoardCell (R : Type) (j : ℕ) := Cell R (Cuts.State (deg j))
abbrev Bins (R : Type) (j e f l d : ℕ) :=
  (R → Panel j e f l) → (R → Panel j e f l) → BoardCell R j → Finset (Word d)

@[expose] def rowScore (mul : Word f → Word f → Word f)
    (c : Word (e/2) → Word e → Word f) (π : Word f →ₗ[𝔽] Word d)
    (P : FoldLayout j e f l) (tag : GridIndex (deg j) ↪ Word (e/2))
    (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (L : Y → I → Word n) (p : X → ℝ) (q : Y → ℝ)
    (B : Bins R j e f l d) (short : Finset (BoardCell R j) → Prop) (μ : ℝ)
    (x : X) (y : Y) :=
  let u := panelView P word row F
  let v := panelView P word row L
  fixedScore mul c π (freeze p u (u x)) (freeze q v (v y)) (cellView P word F)
    (cellView P word L) (cellTag tag row) (B (u x) (v y)) short μ (x,y)

end PolylogExtractors.Mosaic.Joint

end

/-! ## Mass of the passing samples when every bin misses -/

section

open Classical Finset Function

namespace PolylogExtractors.Mosaic.Joint
open Amplify

variable {I J X Y A : Type} [LinearOrder I] [Fintype I] [LinearOrder J] [Fintype J]
  {μ : ℝ} {S U : Finset I} {a : ℕ}

theorem passing (hμ : 0 ≤ μ) (hm : μ < 1) (sub : U ⊆ S)
    (t : Run I J X) (u : Run I J Y) (x : X) (y : Y)
    (tag : Lex (U × J) → A)
    (sep : ∀ i j, tag i = tag j → (ofLex i).2 = (ofLex j).2)
    (z : Lex (U × J) → X × Y → ℝ) (miss : ∀ i, z i (x,y) = μ / (1-μ))
    (D : X × Y → Finset (Lex (U × J)) → Prop)
    (ok : ∀ T : Finset (Lex (U × J)), Set.InjOn tag ↑T → traceOK
      (t U) x T → traceOK (u U) y T → D (x,y) T) :
    prob (tensor (pathWeight μ)) (fun ω => nice S a ω ∧
      ∀ i ∈ U, ¬ dropRow (scan t x) (scan u y) (20*a) U i ω) ≤
    score D z (Fintype.card (Lex (U × J))) μ (x,y) := by
  let E (T : Finset (Lex (U × J))) := T.card ≤ Fintype.card (Lex (U × J)) ∧ D (x,y) T
  let law := coin_source J hμ hm.le
  rw [score_eq_path_mass hm miss]
  refine le_trans (b := prob (pathWeight μ) E) ?_ (le_of_eq ?_)
  swap
  · refine sum_congr rfl fun T _ => ?_
    simp only [E,card_le_univ,true_and]
  rw [← join_prob E,← restrict_tensor law U (fun ω => E (join ω))]
  refine prob_mono (tensor_source I law) ?_
  rintro ω ⟨good,pass⟩
  refine ⟨card_le_univ _,ok _ (nice_inj sub good tag sep) (scan_trace ?_) (scan_trace ?_)⟩
  · exact fun i hi bad => pass i hi ⟨good.1 i (sub hi),Or.inl bad⟩
  exact fun i hi bad => pass i hi ⟨good.1 i (sub hi),Or.inr bad⟩

end PolylogExtractors.Mosaic.Joint

end
