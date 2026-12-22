module

public import PEExactGridCosts
public import WVote

public section
noncomputable section

/-! # Logarithmic bounds on complex matrix rank -/

section

namespace PolylogExtractors.Mosaic
open Classical Finset

variable {X Y I : Type} {F G : X → Y → ℂ} {L T : ℕ}

/-- The ordinary complex rank of the table is at most `2 ^ L`. -/
@[expose] def Price (L : ℕ) (F : X → Y → ℂ) : Prop :=
  (Matrix.of F).rank ≤ 2 ^ L

namespace Price

theorem mono (h : Price L F) (ht : L ≤ T) : Price T F :=
  Nat.le_trans h (Nat.pow_le_pow_right (by decide) ht)

theorem sep [Fintype Y] (u : X → ℂ) (v : Y → ℂ) :
    Price 0 (fun x y => u x * v y) :=
  Matrix.rank_vecMulVec_le u v

theorem const [Fintype Y] (u : ℂ) : Price 0 (fun (_ : X) (_ : Y) => u) := by
  simpa only [mul_one] using sep (fun _ : X => u) (fun _ : Y => 1)

private theorem pre [Fintype Y] {U V : Type} [Fintype V] (h : Price L F)
    (a : U → X) (b : V → Y) : Price L (fun x y => F (a x) (b y)) :=
  ((Matrix.of F).rank_submatrix_le a b).trans h

variable [Fintype X] [Fintype Y]

/-- Repeat rows and columns to obtain a square table on binary words.
Restricting to the embedded indices recovers the original rectangle. -/
private theorem of_words (h : ∀ (n : ℕ) (a : Word n → X) (b : Word n → Y),
    Price L (fun x y => F (a x) (b y))) : Price L F := by
  by_cases hp : Nonempty (X × Y)
  · let : Nonempty X := hp.map Prod.fst
    let : Nonempty Y := hp.map Prod.snd
    let n := max (Fintype.card X) (Fintype.card Y)
    have size : n ≤ Fintype.card (Word n) := by
      rw [show Fintype.card (Word n) = 2 ^ n by simp [Word, ZMod.card]]
      exact Nat.lt_two_pow_self.le
    obtain ⟨a⟩ := Function.Embedding.nonempty_of_card_le ((le_max_left _ _).trans size)
    obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le ((le_max_right _ _).trans size)
    simpa only [Function.leftInverse_invFun a.injective _,
      Function.leftInverse_invFun b.injective _] using
      pre (h n (Function.invFun a) (Function.invFun b)) a b
  · have eq : F = fun _ _ => 0 := funext fun x => funext fun y => (hp ⟨(x, y)⟩).elim
    rw [eq]
    exact (const 0).mono (Nat.zero_le _)

theorem mul (h : Price L F) (g : Price T G) :
    Price (L + T) (fun x y => F x y * G x y) := by
  apply of_words
  intro n a b
  rw [Price, pow_add]
  exact (WalshRank.rank_hadamard_le ((Matrix.of F).submatrix a b)
    ((Matrix.of G).submatrix a b)).trans (Nat.mul_le_mul (pre h a b) (pre g a b))

theorem add (h : Price L F) (g : Price L G) :
    Price (L + 1) (fun x y => F x y + G x y) := by
  apply of_words
  intro n a b
  rw [Price, pow_succ, mul_two]
  exact (WalshRank.rank_add_le ((Matrix.of F).submatrix a b)
    ((Matrix.of G).submatrix a b)).trans (Nat.add_le_add (pre h a b) (pre g a b))

theorem sub (h : Price L F) (g : Price L G) :
    Price (L + 1) (fun x y => F x y - G x y) := by
  simpa only [sub_eq_add_neg, mul_neg_one] using h.add (g.mul (const (-1)))

theorem sum (s : Finset I) (A : I → X → Y → ℂ) (hs : s.card ≤ 2 ^ T)
    (h : ∀ i ∈ s, Price L (A i)) : Price (T + L) (fun x y => ∑ i ∈ s, A i x y) := by
  apply of_words
  intro n a b
  let B : I → WalshRank.CM n := fun i => (Matrix.of (A i)).submatrix a b
  have eq : Matrix.of (fun x y => ∑ i ∈ s, A i (a x) (b y)) = ∑ i ∈ s, B i := by
    ext x y
    simp only [Matrix.sum_apply, Matrix.of_apply, B, Matrix.submatrix_apply]
  rw [Price, eq, pow_add]
  calc
    _ ≤ ∑ i ∈ s, (B i).rank := WalshRank.rank_sum_le s B
    _ ≤ ∑ _i ∈ s, 2 ^ L := sum_le_sum fun i hi => pre (h i hi) a b
    _ = s.card * 2 ^ L := by rw [sum_const, smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hs

theorem prod (s : Finset I) (A : I → X → Y → ℂ) (h : ∀ i ∈ s, Price L (A i)) :
    Price (s.card * L) (fun x y => ∏ i ∈ s, A i x y) := by
  induction s using Finset.induction_on with
  | empty => simpa using (const (X := X) (Y := Y) 1)
  | @insert i s hi ih =>
    have rest := ih fun j hj => h j (mem_insert_of_mem hj)
    rw [card_insert_of_notMem hi, add_mul, one_mul, Nat.add_comm]
    simp only [prod_insert hi]
    exact (h i (mem_insert_self i s)).mul rest

end Price
end PolylogExtractors.Mosaic

end

/-! ## Multiplication by a comparison of separate labels -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {X Y A : Type} [Fintype X] [Fintype Y] [Fintype A]

private def rad (t : A → Bool) (i : A) : ℂ := if t i = true then 1 else -1

omit [Fintype A] in
private theorem rad_norm (t : A → Bool) (i : A) : ‖rad t i‖ = 1 := by
  unfold rad
  split <;> simp

private theorem rad_prod (a b : A) :
    ∑ t : A → Bool, rad t a * rad t b =
      (Fintype.card (A → Bool) : ℂ) * (if a = b then 1 else 0) := by
  by_cases e : a = b
  · subst b
    have he (t : A → Bool) : rad t a * rad t a = 1 := by unfold rad; split <;> simp
    simp [he]
  rw [ite_eq_right e,mul_zero]
  let flip (t : A → Bool) (i : A) := if i = a then !(t i) else t i
  refine sum_ninvolution flip ?_ ?_ (fun _ => mem_univ _) ?_
  · intro t
    cases ha : t a <;> cases hb : t b <;> simp [rad,flip,Ne.symm e,ha,hb]
  · intro t _ ht
    have he := congrFun ht a
    cases ha : t a <;> simp [flip,ha] at he
  intro t
  funext i
  by_cases hi : i = a <;> simp [flip,hi]

/-- The table may already include the two marginal weights and indicators
of restrictions on those marginals. -/
@[expose] def against (F : X → Y → ℂ) (b : ℝ) : Prop :=
  ∀ (u : X → ℂ) (v : Y → ℂ), (∀ x, ‖u x‖ ≤ 1) → (∀ y, ‖v y‖ ≤ 1) →
    ‖∑ x, ∑ y, F x y * u x * v y‖ ≤ b

variable {F : X → Y → ℂ} {b : ℝ}

theorem against.total (h : against F b) : ‖∑ x, ∑ y, F x y‖ ≤ b := by
  simpa only [mul_one] using
    h (fun _ => 1) (fun _ => 1) (fun _ => norm_one.le) (fun _ => norm_one.le)

/-- Equality is an average of separate signs on arbitrary finite alphabets. -/
theorem against.diagonal (h : against F b) (f : X → A) (g : Y → A) :
    against (fun x y => F x y * (if f x = g y then 1 else 0)) b := by
  intro u v hu hv
  let N := Fintype.card (A → Bool)
  let T (t : A → Bool) (x : X) (y : Y) :=
    F x y * (u x * rad t (f x)) * (v y * rad t (g y))
  have ht (t : A → Bool) : ‖∑ x, ∑ y, T t x y‖ ≤ b :=
    h _ _ (fun x => by simpa only [norm_mul,rad_norm,mul_one] using hu x)
      (fun y => by simpa only [norm_mul,rad_norm,mul_one] using hv y)
  have eq : ∑ t, ∑ x, ∑ y, T t x y =
      (N : ℂ) * (∑ x, ∑ y, F x y * (if f x = g y then 1 else 0) * u x * v y) := by
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    have he (t : A → Bool) : T t x y =
        (F x y * u x * v y) * (rad t (f x) * rad t (g y)) := by unfold T; ac_rfl
    simp only [he,← mul_sum,rad_prod,N]
    ac_rfl
  have hn : 0 < (N : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (A → Bool))
  have bound : ‖∑ t, ∑ x, ∑ y, T t x y‖ ≤ (N:ℝ) * b :=
    (norm_sum_le _ _).trans ((sum_le_sum (fun t _ => ht t)).trans_eq (by
      rw [sum_const,card_univ,nsmul_eq_mul]))
  rw [eq,norm_mul,Complex.norm_natCast] at bound
  exact (mul_le_mul_iff_right₀ hn).mp bound

end PolylogExtractors.Mosaic.Joint

end

/-! ## Passing separate complex weights through the selected site readings -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {X Y A D : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype D]
  {p : X → ℝ} {q : Y → ℝ}

theorem signed_image (hp : Source p 0) (f : X → A) (u : X → ℂ) (hu : ∀ x, ‖u x‖ ≤ 1) :
    ∃ v : A → ℂ, (∀ i, ‖v i‖ ≤ 1) ∧ ∀ F : A → ℂ,
      ∑ i, (marginalLaw p f i : ℂ) * v i * F i = ∑ x, (p x : ℂ) * u x * F (f x) := by
  let a := marginalLaw p f
  let b (i : A) := ∑ x, if f x = i then (p x : ℂ) * u x else 0
  have hb (i : A) : ‖b i‖ ≤ a i := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
    by_cases he : f x = i
    · rw [ite_eq_left he,ite_eq_left he,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (hp.1 x)]
      exact mul_le_of_le_one_right (hp.1 x) (hu x)
    simp [he]
  let v (i : A) := b i / (a i : ℂ)
  have hz (i : A) (h : a i = 0) : b i = 0 := norm_le_zero_iff.mp ((hb i).trans_eq h)
  refine ⟨v,?_,?_⟩
  · intro i
    by_cases h : a i = 0
    · simp [v,hz i h]
    have pos := lt_of_le_of_ne ((norm_nonneg _).trans (hb i)) (Ne.symm h)
    rw [show v i = b i / (a i : ℂ) from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos pos,div_le_one₀ pos]
    exact hb i
  intro F
  have hv (i : A) : (a i : ℂ)*v i = b i := by
    by_cases h : a i = 0
    · simp [h,hz i h]
    exact mul_div_cancel₀ _ (by exact_mod_cast h)
  change ∑ i, (a i : ℂ) * v i * F i = _
  simp_rw [hv,b,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (f x) (mem_univ _),ite_eq_left rfl]
  exact fun i _ hi => by rw [ite_eq_right hi.symm,zero_mul]

theorem against.pull {C : ℝ} {F : A → D → ℂ}
    (hp : Source p 0) (hq : Source q 0) (f : X → A) (g : Y → D)
    (h : against (fun i j => (marginalLaw p f i : ℂ) * marginalLaw q g j * F i j) C) :
    against (fun x y => (p x : ℂ) * q y * F (f x) (g y)) C := by
  intro u v hu hv
  obtain ⟨a,ha,hA⟩ := signed_image hp f u hu
  obtain ⟨d,hd,hD⟩ := signed_image hq g v hv
  have eq : (∑ i, ∑ j, (marginalLaw p f i : ℂ) * marginalLaw q g j * F i j * a i * d j) =
      ∑ x, ∑ y, (p x : ℂ) * q y * F (f x) (g y) * u x * v y := by
    trans ∑ i, (marginalLaw p f i : ℂ) * a i *
      (∑ j, (marginalLaw q g j : ℂ) * d j * F i j)
    · refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ac_rfl
    rw [hA]
    refine sum_congr rfl fun x _ => ?_
    rw [hD,mul_sum]
    exact sum_congr rfl fun y _ => by ac_rfl
  rw [← eq]
  exact h a d ha hd

end PolylogExtractors.Mosaic.Joint

end

/-! ## Weighted correlation on a possibly small passing rectangle -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Boxes

variable {X Y : Type} [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}
  {S : Finset X} {T : Finset Y}

/-- Product-weighted complex table restricted to `S × T` and zero elsewhere. -/
@[expose] def boxTable (p : X → ℝ) (q : Y → ℝ) (S : Finset X) (T : Finset Y)
    (M : X → Y → ℂ) (x : X) (y : Y) :=
  if x ∈ S then if y ∈ T then (p x : ℂ) * q y * M x y else 0 else 0

theorem boxTable_sum (M : X → Y → ℂ) (u : X → ℂ) (v : Y → ℂ) :
    ∑ x, ∑ y, boxTable p q S T M x y * u x * v y =
      ∑ x ∈ S, ∑ y ∈ T, (p x : ℂ) * q y * M x y * u x * v y := by
  rw [← sum_subset (subset_univ S) (f := fun x =>
    ∑ y, boxTable p q S T M x y * u x * v y)
    (by intro x _ hx; simp [boxTable,hx])]
  refine sum_congr rfl fun x hx => ?_
  simp [boxTable,hx,ite_mul]

theorem trim {δ : ℝ} (hd : 0 < δ) (M : X → Y → ℂ) (hm : ∀ x y, ‖M x y‖ ≤ 1)
    (hp : Source p 0) (hq : Source q 0)
    (big : δ ≤ wt p S → δ ≤ wt q T →
      against (fun x y => (cond p S x : ℂ) * cond q T y * M x y) δ) :
    against (boxTable p q S T M) δ := by
  intro u v hu hv
  rw [boxTable_sum]
  have small : ‖∑ x ∈ S, ∑ y ∈ T, (p x : ℂ) * q y * M x y * u x * v y‖ ≤
      wt p S * wt q T := by
    rw [← side_product]
    unfold boxMass onBox
    refine (norm_sum_le _ _).trans <| sum_le_sum fun x _ =>
      (norm_sum_le _ _).trans <| sum_le_sum fun y _ => ?_
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp.1 x),
      abs_of_nonneg (hq.1 y),mul_one]
    have hx := hp.1 x
    have hy := hq.1 y
    exact (mul_le_of_le_one_right (by positivity) (hv y)).trans
      ((mul_le_of_le_one_right (by positivity) (hu x)).trans
        (mul_le_of_le_one_right (by positivity) (hm x y)))
  have a : wt p S ≤ 1 := (up hp.1 (subset_univ S)).trans_eq hp.2.1
  have b : wt q T ≤ 1 := (up hq.1 (subset_univ T)).trans_eq hq.2.1
  have left := mul_le_of_le_one_right (nn hp.1 S) b
  have right := mul_le_of_le_one_left (nn hq.1 T) a
  rcases le_total δ (wt p S) with hs|hs
  · rcases le_total δ (wt q T) with ht|ht
    · have bound := big hs ht u v hu hv
      have pos := mul_pos (hd.trans_le hs) (hd.trans_le ht)
      have eq : (∑ x, ∑ y, (cond p S x : ℂ) * cond q T y * M x y * u x * v y) =
          (∑ x ∈ S, ∑ y ∈ T, (p x : ℂ) * q y * M x y * u x * v y) /
            ((wt p S * wt q T : ℝ) : ℂ) := by
        rw [sum_div, ← sum_subset (subset_univ S) (f := fun x => ∑ y,
            (Boxes.cond p S x : ℂ) * Boxes.cond q T y * M x y * u x * v y)
          (by intro x _ hx; simp [Boxes.cond,hx])]
        refine sum_congr rfl fun x hx => ?_
        rw [sum_div, ← sum_subset (subset_univ T) (f := fun y =>
            (Boxes.cond p S x : ℂ) * Boxes.cond q T y * M x y * u x * v y)
          (by intro y _ hy; simp [Boxes.cond,hy])]
        refine sum_congr rfl fun y hy => ?_
        simp only [Boxes.cond,hx,hy,↓reduceIte,Complex.ofReal_div,Complex.ofReal_mul]
        rw [div_mul_div_comm,div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_eq_mul_div]
      rw [eq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,div_le_iff₀ pos] at bound
      exact bound.trans (mul_le_of_le_one_right hd.le (left.trans a))
    exact small.trans (right.trans ht)
  exact small.trans (left.trans hs)

end PolylogExtractors.Mosaic.Joint

end

/-! ## A masked product estimate on the original passing rectangle -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Boxes

variable {X Y : Type} [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}
  {S : Finset X} {T : Finset Y} {e f l h g : ℕ}
  {mul : Word f → Word f → Word f} {c : Word (e/2) → Word e → Word f}

/-- Product of complex signs from binary linear tests of the tagged products of sitewise sums. -/
@[expose] def tagValue (mul : Word f → Word f → Word f) (c : Word (e/2) → Word e → Word f)
    (i : Fin h → Word (e/2)) (β : Fin h → Word f →ₗ[ZMod 2] ZMod 2)
    (x y : TagInput e f l h) :=
  ∏ j, if β j (taggedProduct mul c (i j) (x j + y j)) = 0 then (1:ℂ) else -1

theorem mask_box (hc : MaskTagCorrelation l mul c)
    (hg : 1 ≤ g) (he : g = (h+1)/2) (hw : 2*g ≤ 2^(e/2))
    (i : Fin h → Word (e/2)) (G : Fin g ↪ Fin h)
    (β : Fin h → Word f →ₗ[ZMod 2] ZMod 2) (hb : ∀ j, β j ≠ 0)
    (a : X → TagInput e f l h) (b : Y → TagInput e f l h)
    (hp : Source p 0) (hq : Source q 0) (ha : RawCaps p S G a) (hd : RawCaps q T G b)
    (M : (Fin h → Word e) → (Fin h → Word e) → ℂ)
    (hm : ∀ x y, ‖M x y‖ ≤ 1)
    (hs : ∀ x y, M x y ≠ 0 →
      g ≤ 100*(univ.filter fun j => TagSingle i (x+y) (G j)).card) :
    against (boxTable p q S T (fun x y =>
      M (fun j => (a x j).1) (fun j => (b y j).1) * tagValue mul c i β (a x) (b y)))
        (tagError g e) := by
  let F (x y : TagInput e f l h) :=
    M (fun j => (x j).1) (fun j => (y j).1) * tagValue mul c i β x y
  have bound (x y : TagInput e f l h) : ‖F x y‖ ≤ 1 := by
    have norm : ‖tagValue mul c i β x y‖ = 1 := by
      rw [tagValue,norm_prod]
      refine prod_eq_one fun _ _ => ?_
      split <;> simp
    unfold F
    rw [norm_mul,norm,mul_one]
    exact hm _ _
  refine trim (tagError_pos _ _) (fun x y => F (a x) (b y))
    (fun _ _ => bound _ _) hp hq ?_
  intro hS hT
  have hp' := is_source hp.1 ((tagError_pos _ _).trans_le hS)
  have hq' := is_source hq.1 ((tagError_pos _ _).trans_le hT)
  refine against.pull (F := F) hp' hq' a b ?_
  intro u v hu hv
  have corr := hc h g hg he hw i G β _ _ u v M hb
    (ha.normalize hp hS) (hd.normalize hq hT) hu hv hm hs
  refine le_trans (le_of_eq (congrArg norm ?_)) corr
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  unfold F tagValue
  ac_rfl

end PolylogExtractors.Mosaic.Joint

end
