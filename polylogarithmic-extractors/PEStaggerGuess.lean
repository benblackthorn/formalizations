module

public import PEStaggerSurprise

public section
noncomputable section

open PolylogExtractors.Compression renaming ind → flag

/-! # The expected likelihood ratio against any conditional prediction -/

section

namespace PolylogExtractors.Stagger.Info
open ApproximateDuality Finset
open Classical

variable {Ω α β γ : Type}

/-- The record W determines the observation V. -/
@[expose] def Gives (W : Ω → β) (V : Ω → γ) : Prop :=
  ∀ ⦃x y⦄, W x = W y → V x = V y

theorem Gives.trans {δ : Type} {W : Ω → β} {V : Ω → γ} {T : Ω → δ}
    (h : Gives W V) (k : Gives V T) : Gives W T := fun _ _ e => k (h e)

theorem Gives.pair {δ : Type} {W : Ω → β} {V : Ω → γ} {T : Ω → δ}
    (h : Gives W V) (k : Gives W T) : Gives W (fun x => (V x,T x)) :=
  fun _ _ e => Prod.ext (h e) (k e)

theorem Gives.right {V : Ω → γ} {W : Ω → β} : Gives (fun x => (V x,W x)) W :=
  fun _ _ => congrArg Prod.snd

theorem Gives.refl (W : Ω → β) : Gives W W := fun _ _ e => e

/-- A nonnegative sub-probability vector determined by the record W. -/
structure Predictor [Fintype α] (W : Ω → β) (F : Ω → α → ℝ) : Prop where
  given : Gives W F
  nonneg : ∀ x i, 0 ≤ F x i
  total : ∀ x, ∑ i, F x i ≤ 1

variable [Fintype Ω] [Fintype α] (p : Law Ω) (X : Ω → α) {W : Ω → β}
  {F : Ω → α → ℝ} {w : Ω → ℝ}

private theorem expand_ratio (hf : Predictor W F) (hw : Gives W w) (x : Ω) :
    p.mass x * (w x * (F x (X x) / prob p X W x)) =
      ∑ y, p.mass y * (w y * ∑ i, F y i *
        (if (X x,W x) = (i,W y) then p.mass x / atom p (fun z => (X z,W z)) x else 0)) := by
  let c := p.mass x / atom p (fun z => (X z,W z)) x
  have h (y : Ω) :
      p.mass y * (w y * ∑ i, F y i * (if (X x,W x) = (i,W y) then c else 0)) =
        (if W x = W y then p.mass y else 0) * (w x * (F x (X x) * c)) := by
    by_cases he : W x = W y
    · simp only [Prod.mk.injEq, he, and_true, ite_true, mul_ite, mul_zero,
        sum_ite_eq, mem_univ, hw he, hf.given he]
    · simp [Prod.mk.injEq, he]
  change _ = ∑ y, p.mass y * (w y * ∑ i, F y i * (if (X x,W x) = (i,W y) then c else 0))
  simp_rw [h]
  rw [← sum_mul, prob, div_div_eq_mul_div]
  change _ = atom p W x * (w x * (F x (X x) * c))
  unfold c
  ring

/-- The expectation of a predicted likelihood ratio is at most one, even
when restricted to the rows on which the record-dependent weight is positive. -/
theorem ratio_le (hf : Predictor W F) (hw : Gives W w) (hp : ∀ x, 0 ≤ w x) :
    mean p (fun x => w x * (F x (X x) / prob p X W x)) ≤ mean p w := by
  rw [mean, mean]
  simp_rw [expand_ratio p X hf hw]
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_sum, ← mul_sum, sum_comm]
  refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (hp y) ?_) (p.nonneg y)
  refine le_trans (sum_le_sum fun i _ => ?_) (hf.total y)
  rw [← mul_sum]
  apply mul_le_of_le_one_right (hf.nonneg y i)
  refine le_trans (le_of_eq ?_) (sum_div_atom_le p (fun z => (X z,W z)) (i,W y))
  refine sum_congr rfl fun x _ => ?_
  by_cases h : (X x,W x) = (i,W y) <;> simp only [h,ite_true,ite_false]

/-- The compensated charge is bounded in expectation by the surprise difference. -/
theorem estimate (hf : Predictor W F) (hw : Gives W w) (hp : ∀ x, 0 ≤ w x)
    (hfpos : ∀ x, 0 < p.mass x → 0 < F x (X x)) :
    mean p (fun x => w x * penalty (F x (X x) / prob p X W x)) ≤
      mean p (fun x => w x * (-bits (F x (X x)) - surprise p X W x)) := by
  let r := fun x => F x (X x) / prob p X W x
  have h := ratio_le p X hf hw hp
  have aux : mean p (fun x => 1 / Real.log 2 * (w x * r x - w x)) ≤ 0 := by
    rw [mean_scale, mean_sub]
    exact mul_nonpos_of_nonneg_of_nonpos
      (one_div_nonneg.mpr log_two_pos'.le) (sub_nonpos.mpr h)
  calc
    _ = mean p (fun x => 1 / Real.log 2 * (w x * r x - w x) +
          w x * (-bits (F x (X x)) - surprise p X W x)) := by
      refine mean_congr fun x hx => ?_
      rw [penalty_eq (div_pos (hfpos x hx) (prob_pos p X W hx)),
        bits_div (hfpos x hx) (prob_pos p X W hx), surprise]
      dsimp only [r]
      ring
    _ ≤ _ := by rw [mean_add]; exact add_le_of_nonpos_left aux

end PolylogExtractors.Stagger.Info

end

/-! ## Prediction from a smaller record and prediction by the uniform law -/

section

namespace PolylogExtractors.Stagger.Info
open ApproximateDuality Finset
open Classical

variable {Ω α β γ : Type} [Fintype Ω] [Fintype α]
  (p : Law Ω) (X : Ω → α) (W : Ω → β) (V : Ω → γ)

/-- The conditional law given the record V. The all-zero vector on a null
record is harmless in the likelihood calculation. -/
@[expose] def prediction (x : Ω) (i : α) :=
  (∑ y, if (i,V x) = (X y,V y) then p.mass y else 0) / atom p V x

omit [Fintype α] in
theorem prediction_actual (x : Ω) :
    prediction p X V x (X x) = prob p X V x := by
  rw [prediction, prob]
  refine congrArg (fun y => y / atom p V x) (sum_congr rfl fun t _ => ?_)
  by_cases h : (X x,V x) = (X t,V t) <;> simp only [h,ite_true,ite_false]

theorem prediction_valid (h : Gives W V) : Predictor W (prediction p X V) := by
  constructor
  · intro x y e
    funext i
    rw [prediction, prediction, atom_eq_of_eq p V (h e), h e]
  · intro x i
    exact div_nonneg (sum_nonneg fun _ _ => by split <;> simp [p.nonneg]) (atom_nonneg p _ _)
  · intro x
    unfold prediction
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [sum_comm]
    have eq (y : Ω) : (∑ i, if (i,V x) = (X y,V y) then p.mass y else 0) =
        if V x = V y then p.mass y else 0 := by
      by_cases e : V x = V y <;> simp [Prod.mk.injEq, e]
    simp_rw [eq]
    rw [← div_eq_mul_inv]
    exact div_self_le_one (atom p V x)

/-- Apply `penalty` to the ratio of the realized conditional mass given `V` to that given `W`. -/
@[expose] def charge (x : Ω) := penalty (prob p X V x / prob p X W x)

theorem charge_bound (h : Gives W V) {w : Ω → ℝ} (hw : Gives W w) (hp : ∀ x, 0 ≤ w x) :
    mean p (fun x => w x * charge p X W V x) ≤
      mean p (fun x => w x * (surprise p X V x - surprise p X W x)) :=
  by
    have e := estimate p X (prediction_valid p X W V h) hw hp (fun x hx => by
      rw [prediction_actual]; exact prob_pos p X V hx)
    simp only [prediction_actual] at e
    exact e

theorem charge_information (h : Gives W V) :
    mean p (charge p X W V) ≤ givenH p X V - givenH p X W := by
  have c := charge_bound p X W V h (w := fun _ => 1) (fun _ _ _ => rfl) (fun _ => zero_le_one)
  simp only [one_mul, mean_sub, mean_surprise] at c
  exact c

omit [Fintype α] in
theorem charge_close {x : Ω} (hx : 0 < p.mass x) (h : charge p X W V x < 1) :
    |surprise p X W x - surprise p X V x| ≤ 4 := by
  have hc := penalty_controls (div_pos (prob_pos p X V hx) (prob_pos p X W hx)) h
  rw [bits_div (prob_pos p X V hx) (prob_pos p X W hx)] at hc
  rw [surprise, surprise, neg_sub_neg]
  exact hc

/-- Charge for predicting by the uniform distribution on 2^d letters. -/
@[expose] def flatCharge (d : ℕ) (x : Ω) := penalty (1/(2:ℝ)^d / prob p X W x)

variable {d : ℕ}

theorem flat_bound (hd : Fintype.card α = 2^d)
    {w : Ω → ℝ} (hw : Gives W w) (hp : ∀ x, 0 ≤ w x) :
    mean p (fun x => w x * flatCharge p X W d x) ≤
      mean p (fun x => w x * ((d:ℝ) - surprise p X W x)) := by
  have hf : Predictor W (fun _ (_ : α) => 1/(2:ℝ)^d) := by
    refine ⟨fun _ _ _ => rfl, fun _ _ => by positivity, fun _ => ?_⟩
    rw [sum_const, card_univ, hd, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_div_cancel₀ _ (by positivity)]
  have h := estimate p X hf hw hp (fun _ _ => by positivity)
  rw [bits_div (by norm_num) (by positivity), bits_one, bits_two_pow, zero_sub, neg_neg] at h
  exact h

theorem flat_deficit (hd : Fintype.card α = 2^d) :
    mean p (flatCharge p X W d) ≤ (d:ℝ) - givenH p X W := by
  have h := flat_bound p X W hd (w := fun _ => 1) (fun _ _ _ => rfl) (fun _ => zero_le_one)
  simp only [one_mul, mean_sub, mean_const, mean_surprise] at h
  exact h

omit [Fintype α] in
theorem flat_close {x : Ω} (hx : 0 < p.mass x) (h : flatCharge p X W d x < 1) :
    |surprise p X W x - d| ≤ 4 := by
  have c := penalty_controls
    (div_pos (by positivity : 0 < (1:ℝ)/2^d) (prob_pos p X W hx)) h
  rw [bits_div (by positivity) (prob_pos p X W hx), bits_div (by norm_num) (by positivity),
    bits_one, bits_two_pow, zero_sub, sub_eq_add_neg, add_comm] at c
  rw [surprise, sub_eq_add_neg]
  exact c

end PolylogExtractors.Stagger.Info

end

/-! ## Conditional entropy of finite records -/

section

namespace PolylogExtractors.Stagger.Info
open ApproximateDuality Finset
open Classical

variable {Ω α β γ δ : Type} [Fintype Ω] (p : Law Ω)
  {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {T : Ω → δ}

/-- Joint record. -/
@[expose] def join (Y : Ω → β) (Z : Ω → γ) (x : Ω) := (Y x, Z x)

omit [Fintype Ω] in
theorem join_eq (Y : Ω → β) (Z : Ω → γ) (x y : Ω) :
    join Y Z x = join Y Z y ↔ Y x = Y y ∧ Z x = Z y := by
  simp only [join, Prod.mk.injEq]

theorem cond_upper (X : Ω → α) (Y : Ω → β) : givenH p X Y ≤ ent p X :=
  sub_le_iff_le_add.mpr (ent_pair_le p X Y)

theorem cond_add (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    givenH p (join X Y) Z = givenH p X (join Y Z) + givenH p Y Z := by
  have h : ent p (join (join X Y) Z) = ent p (join X (join Y Z)) :=
    ent_congr p _ _ fun x y => by simp only [join_eq, and_assoc]
  unfold givenH
  change ent p (join (join X Y) Z) - ent p Z = ent p (join X (join Y Z)) -
    ent p (join Y Z) + (ent p (join Y Z) - ent p Z)
  rw [h]
  ring

theorem cond_det (h : Gives (join Y Z) X) : givenH p X Z ≤ givenH p Y Z :=
  sub_le_sub (ent_le_of_det p (join Y Z) (join X Z) fun _ _ e =>
    Prod.ext (h e) ((join_eq Y Z _ _).mp e).2) le_rfl

theorem cond_same (e : ∀ x y, Z x = Z y → (X x = X y ↔ Y x = Y y)) :
    givenH p X Z = givenH p Y Z := by
  apply le_antisymm
  · exact cond_det p fun _ _ he => (e _ _ (congrArg Prod.snd he)).mpr (congrArg Prod.fst he)
  · exact cond_det p fun _ _ he => (e _ _ (congrArg Prod.snd he)).mp (congrArg Prod.fst he)

end PolylogExtractors.Stagger.Info

end

/-! ## Refining the conditioning record -/

section

namespace PolylogExtractors.Stagger.Info
open ApproximateDuality Finset
open Classical

variable {Ω α β γ δ : Type} [Fintype Ω] (p : Law Ω)
  {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {T : Ω → δ}

theorem cond_join_le (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    givenH p X (join Y Z) ≤ givenH p X Z := by
  have h := ent_submod p X Y Z
  unfold givenH join
  linarith only [h]

theorem cond_decreases (X : Ω → α) (h : Gives Y Z) : givenH p X Y ≤ givenH p X Z := by
  have he : ent p (join Y Z) = ent p Y :=
    ent_congr p _ _ fun x y => by
      rw [join_eq]
      exact ⟨And.left,fun e => ⟨e,h e⟩⟩
  have hd : ent p (join X (join Y Z)) = ent p (join X Y) :=
    ent_congr p _ _ fun x y => by
      simp only [join_eq]
      exact ⟨fun e => ⟨e.1,e.2.1⟩,fun e => ⟨e.1,e.2,h e.2⟩⟩
  have u := cond_join_le p X Y Z
  change ent p (join X (join Y Z)) - ent p (join Y Z) ≤ givenH p X Z at u
  rw [hd, he] at u
  exact u

theorem cond_record (X : Ω → α) (e : ∀ x y, Y x = Y y ↔ Z x = Z y) :
    givenH p X Y = givenH p X Z :=
  le_antisymm (cond_decreases p X fun x y => (e x y).mp)
    (cond_decreases p X fun x y => (e x y).mpr)

theorem cond_switch (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    givenH p X Z - givenH p X (join Y Z) = givenH p Y Z - givenH p Y (join X Z) := by
  have h : givenH p (join X Y) Z = givenH p (join Y X) Z :=
    cond_same p fun _ _ _ => by simp only [join_eq, and_comm]
  rw [cond_add, cond_add] at h
  linarith only [h]

end PolylogExtractors.Stagger.Info

end

/-! ## Bounding conditional entropy by the alphabet size -/

section

namespace PolylogExtractors.Stagger.Info
open ApproximateDuality Finset
open Classical

variable {Ω α β γ δ : Type} [Fintype Ω] (p : Law Ω)
  {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {T : Ω → δ}

theorem cond_size [Fintype α] {d : ℕ} (hd : Fintype.card α = 2^d)
    (X : Ω → α) (Y : Ω → β) : givenH p X Y ≤ d := by
  have h := flat_deficit p X Y hd
  apply sub_nonneg.mp
  refine le_trans ?_ h
  rw [mean]
  exact sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (penalty_nonneg _)

end PolylogExtractors.Stagger.Info

end

/-! ## Bounding entropy by the alphabet size -/

section

namespace PolylogExtractors.Stagger.Info
open ApproximateDuality Finset
open Classical

variable {Ω α β γ δ : Type} [Fintype Ω] (p : Law Ω)
  {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {T : Ω → δ}

theorem entropy_size [Fintype α] {d : ℕ} (hd : Fintype.card α = 2^d)
    (X : Ω → α) : ent p X ≤ d := by
  have h := cond_size p hd X (fun _ => ())
  rw [givenH, ent_const, sub_zero] at h
  exact (ent_le_of_det p (fun x => (X x,())) X fun _ _ e => congrArg Prod.fst e).trans h

end PolylogExtractors.Stagger.Info

end

/-! ## Guessing one coarse coordinate from the record -/

section

namespace PolylogExtractors.Stagger.Info
open ApproximateDuality Finset
open Classical

theorem flag_nonneg (P : Prop) : 0 ≤ flag P := (Compression.unit P).1

theorem flag_le_one (P : Prop) : flag P ≤ 1 := (Compression.unit P).2

variable {Ω α β : Type} [Fintype Ω] [Fintype α]
  (p : Law Ω) (X : Ω → α) (W : Ω → β) {d : ℕ}

omit [Fintype α] in
private theorem cap_of_flat {x : Ω} (hx : 0 < p.mass x)
    (h : flatCharge p X W d x < 1) : prob p X W x ≤ 16 / 2^d := by
  have e := (abs_le.mp (flat_close p X W hx h)).1
  by_contra! u
  have lt : bits (16 / 2^d) < bits (prob p X W x) :=
    div_lt_div_of_pos_right (Real.log_lt_log (by positivity) u) log_two_pos'
  rw [bits_div (by norm_num) (by positivity), bits_two_pow,
    show bits 16 = 4 by rw [show (16:ℝ) = 2^4 by norm_num, bits_two_pow]; norm_num] at lt
  unfold surprise at e
  linarith

/-- Guess a single coarse coordinate. Its probability costs a small multiple
of the uniform probability and the entropy deficit of this coordinate. -/
theorem guess (hd : Fintype.card α = 2^d) (g : Ω → α) (hg : Gives W g) :
    mean p (fun x => flag (X x = g x)) ≤ 16 / 2^d + ((d:ℝ) - givenH p X W) := by
  let F := fun x i => flag (i = g x)
  have hF : Predictor W F := by
    refine ⟨fun x y e => ?_, fun _ _ => flag_nonneg _, fun x => ?_⟩
    · dsimp only [F]; rw [hg e]
    · simp [F, flag]
  have b := ratio_le p X hF (w := fun _ => 1) (fun _ _ _ => rfl) (fun _ => zero_le_one)
  simp only [one_mul, mean_const] at b
  let r := fun x => F x (X x) / prob p X W x
  have h : mean p r ≤ 1 := b
  calc
    _ ≤ mean p (fun x => (16/2^d)*r x + flatCharge p X W d x) := by
      refine mean_mono fun x hx => ?_
      have hr : 0 ≤ (16/2^d)*r x :=
        mul_nonneg (by positivity) (div_nonneg (hF.nonneg _ _) (prob_pos p X W hx).le)
      have h0 : 0 ≤ flatCharge p X W d x := penalty_nonneg _
      by_cases e : X x = g x
      · rw [flag, ite_eq_left e]
        rcases lt_or_ge (flatCharge p X W d x) 1 with he|he
        · have cap := cap_of_flat p X W hx he
          apply le_add_of_le_of_nonneg _ h0
          simp only [r, F, flag, ite_eq_left e, mul_one_div]
          exact (one_le_div (prob_pos p X W hx)).mpr cap
        · exact le_add_of_nonneg_of_le hr he
      · rw [flag, ite_eq_right e]
        exact add_nonneg hr h0
    _ ≤ _ := by
      rw [mean_add, mean_scale]
      exact add_le_add (mul_le_of_le_one_right (by positivity) h) (flat_deficit p X W hd)

end PolylogExtractors.Stagger.Info

end
