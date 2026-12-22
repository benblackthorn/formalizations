module

public import PEExerciseProducts
import PEInputSizes
import PEProofs

public section
noncomputable section

/-! # A one-sided correlation example with an actual exception filter -/

section

namespace PolylogExtractors.Exercise
open Classical Finset

theorem slope_price {C : ℝ} (h : ℕ) {k : ℕ} (a : 0 < k)
    (e : C*h*(precision:ℝ)^2*2 ≤ k) :
    C*h*(precision:ℝ)^2 / 1 * Real.logb 2 (2*(2*k:ℕ)/(k:ℝ)) ≤ k := by
  have u : 2*(2*k:ℕ)/(k:ℝ) = (2:ℝ)^2 := by
    push_cast
    field_simp
  rw [div_one,u,Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one,Nat.cast_ofNat]
  exact e

/-- The first input has only half the entropy and violates slope one. The
second has slope one, and the test zeroes every collision with the rival. -/
theorem slope_applied :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∃ k h : ℕ,
      N < h ∧ 8 ≤ h ∧ h ≤ k ∧
      Source (padded (2*k) k) k ∧ ¬ Spread (padded (2*k) k) id 1 ∧
      Spread (fair (2*k)) id 1 ∧
      |∑ x, ∑ y, padded (2*k) k x * fair (2*k) y * screened x y * phase x y|
        ≤ 1/(2:ℝ)^h := by
  obtain ⟨C,hc,w⟩ := Verified.slope
  refine ⟨C,hc,?_⟩
  intro N
  let h := N+8
  let k := ⌈C*h*(precision:ℝ)^2*2⌉₊ + h
  have hj : 8 ≤ h := by unfold h;omega
  have hk : h ≤ k := Nat.le_add_left _ _
  have hp : k < 2*k := by omega
  have v := padded_source hp.le
  have a := Mosaic.drop_cap v
  have b := Examples.uniform (Nat.zero_le (2*k))
  have e : ∀ x, marginalLaw (padded (2*k) k) id x ≤ 1/(2:ℝ)^(k:ℝ) := by
    intro x
    rw [Real.rpow_natCast]
    simpa [marginalLaw] using v.2.2 x
  have j := combine (ProductTest.profile (two_factors (2*k)) (by decide) le_rfl)
    (Lift.distinct_profile (by decide : 1+1 ≤ 8) (rival (2*k)) (rival (2*k)))
  refine ⟨k,h,by unfold h;omega,hj,hk,v,no_spread hp,all_spread _,?_⟩
  exact w _ _ (2*k) h k 1 precision (8:ℕ) _ _ id id _ (by positivity)
    zero_lt_one le_rfl (by exact_mod_cast (show 1 ≤ precision by decide)) (by norm_num)
    (Nat.cast_le.mpr hj) a b e (all_spread _) j.1 (j.approx a b)
    (slope_price h (by omega) ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))))

end PolylogExtractors.Exercise

end

/-! ## Guessing a selector answer from either summand -/

section

namespace PolylogExtractors.Exercise.Selector
open Finset Classical

variable {C n s : ℕ} {p : Word n → ℝ} {σ : Word n → Word s}

/-- Bound for guessing the sum’s selector from either summand, including error `2^(−2s)`. -/
@[expose] def limit (s : ℕ) : ℝ :=
  (2:ℝ)^(9*s/100) * (1/(2:ℝ)^s) + 1/(2:ℝ)^(2*s)

theorem small (h : 2 ≤ s) : limit s < 1 := by
  have a : (2:ℝ)^(9*s/100) * (1/(2:ℝ)^s) ≤ 1/2 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num), ← pow_succ,one_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have b : 1/(2:ℝ)^(2*s) < 1/2 := by
    exact one_div_lt_one_div_of_lt (by norm_num)
      (by simpa only [pow_one] using (pow_lt_pow_right₀ (by norm_num : (1:ℝ)<2) (show 1 < 2*s by
        omega)))
  exact (add_lt_add_of_le_of_lt a b).trans_eq (by norm_num)

/-- Mass under `p × p` of pairs with `σ (Z x y) = σ (x + y)`. -/
@[expose] def guess (p : Word n → ℝ) (σ : Word n → Word s) (Z : Word n → Word n → Word n) :=
  ∑ x, ∑ y, if σ (x+y) = σ (Z x y) then p x * p y else 0

theorem bound (h : SelectorDomination C σ) (hp : Source p (C*s*scale n^2))
    (Z : Word n → Word n → Word n) (hz : Z = (fun x _ => x) ∨ Z = (fun _ y => y)) :
    guess p σ Z ≤ limit s := by
  have e := h p p hp hp Z hz (fun z w => w = σ z)
  refine le_trans ?_ (le_trans e ?_)
  · unfold guess
    apply le_of_eq
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases v : σ (x+y) = σ (Z x y) <;> simp [v]
  unfold limit
  apply le_of_eq
  congr 2
  trans ∑ x, ∑ y, p x * p y * (1/(2:ℝ)^s)
  · refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => congrArg (p x * p y * ·) ?_
    rw [sum_eq_single (σ (Z x y))]
    · rw [ite_eq_left rfl]; rfl
    · intro z _ hz
      rw [ite_eq_right hz]
    · simp
  simp only [← sum_mul, ← mul_sum, hp.2.1, mul_one, one_mul]

theorem changes {k : ℕ} (hp : Source p k) (a : guess p σ (fun _ y => y) < 1) :
    ∃ x y, 0 < p x ∧ 0 < p y ∧ σ (x+y) ≠ σ y := by
  by_contra! b
  have e (x y) : (if σ (x+y) = σ y then p x * p y else 0) = p x * p y := by
    rcases (hp.1 x).eq_or_lt with u|u
    · simp [← u]
    rcases (hp.1 y).eq_or_lt with v|v
    · simp [← v]
    rw [ite_eq_left (b x y u v)]
  unfold guess at a
  simp only [e, ← mul_sum, hp.2.1, mul_one, lt_self_iff_false] at a

end PolylogExtractors.Exercise.Selector

end

/-! ## Two linked queries that accept and reject inputs in the support -/

section

namespace PolylogExtractors.Exercise.Selector
open Finset Classical

variable {n s k : ℕ} {L : ℝ} {p : Word n → ℝ} {σ : Word n → Word s}

/-- Keep the input at index zero and translate it by `x` at index one. -/
@[expose] def shift (x : Word n) (i : Fin 2) (u : Word n) := if i = 0 then u else u+x

/-- Prescribe the selector of the sum first and of the second summand next. -/
@[expose] def target (σ : Word n → Word s) (x y : Word n) (i : Fin 2) :=
  if i = 0 then σ (x+y) else σ y

/-- Both the original and translated sums attain their prescribed selector values. -/
@[expose] def both (σ : Word n → Word s) (x y u v : Word n) :=
  ∀ i, σ (shift x i u + v) = target σ x y i

/-- A joint selector event varies on support yet admits low-rank approximation under `p × p`. -/
@[expose] def Linked (L : ℝ) (p : Word n → ℝ) (σ : Word n → Word s) : Prop :=
  ∃ x y, 0 < p x ∧ 0 < p y ∧ 0 < p 0 ∧ σ (x+y) ≠ σ y ∧
    both σ x y x y ∧ ¬both σ x y 0 y ∧
    ∃ M : Matrix (Word n) (Word n) ℝ,
      (M.rank : ℝ) ≤ (2:ℝ)^(L*↑(2*s)*(scale n : ℝ)^2) ∧
      (∑ u, ∑ v, if M u v = (if both σ x y u v then 1 else 0)
        then 0 else p u * p v) ≤ 1/(2:ℝ)^(2*s)

theorem linked (a : MultiSelectorRank L σ) (b : guess p σ (fun _ y => y) < 1)
    (hp : Source p k) (z : 0 < p 0) (d : 2 ≤ n) :
    Linked L p σ := by
  obtain ⟨x,y,hx,hy,e⟩ := changes hp b
  have q := Mosaic.drop_cap hp
  refine ⟨x,y,hx,hy,z,e,?_,?_,?_⟩
  · intro i
    by_cases i0 : i = 0 <;> simp [shift, target, i0, ZModModule.add_self]
  · intro b
    exact e (by simpa [shift,target] using (b 0).symm)
  · obtain ⟨M,r,c⟩ := a 2 (2*s) (by decide) d le_rfl _ _ p p q q (shift x)
      (fun _ v => v) (target σ x y)
    refine ⟨M,r, le_trans (le_of_eq ?_) c⟩
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases m : both σ x y u v
    · rw [ite_eq_left m, ite_eq_left (show ∀ i, σ (shift x i u + v) = target σ x y i from m)]
    · rw [ite_eq_right m, ite_eq_right (show ¬∀ i, σ (shift x i u + v) = target σ x y i from m)]

end PolylogExtractors.Exercise.Selector

end

/-! ## Room for domination and two simultaneous queries with a subambient rank bound -/

section

namespace PolylogExtractors.Exercise.Selector
open Finset Classical

open Mosaic

theorem cost {a p : ℕ} (C M t : ℕ) (b : a ≤ p*t) :
    C * (M*a) * t^2 ≤ (t + C*M*p)^4 := by
  calc
    _ ≤ C * (M*(p*t)) * t^2 := by gcongr
    _ = C*M*p * t^3 := by ring
    _ ≤ (t+C*M*p) * (t+C*M*p)^3 := Nat.mul_le_mul (Nat.le_add_left _ _)
      (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
    _ = _ := by ring

theorem room (C₀ C : ℕ) (L : ℝ) (N : ℕ) :
    ∃ i : SelectorCases C₀, let n := i.val.n
                            let s := i.val.s
                            N+2 ≤ s ∧ 2 ≤ n ∧ C*s*scale n^2 < n ∧
                            L*↑(2*s)*(scale n : ℝ)^2 < n := by
  obtain ⟨A,hA⟩ := exists_nat_gt L
  let B := C + 2*A
  obtain ⟨n,k,d,_,h,p⟩ := Examples.sizes 4 (B*(N+2)*scalePrice C₀) 1
  let a := selectorWidth C₀ n
  let s := (N+2)*a
  have ha : 0 < a := by unfold a selectorWidth; positivity
  have hn : k < n := by omega
  have f : B*s*scale n^2 < n :=
    lt_of_le_of_lt ((cost B (N+2) (scale n)
      (width_bounds (C₀ := C₀) (n := n) rfl).2).trans p) hn
  have b : a ≤ s := Nat.le_mul_of_pos_left a (by omega)
  refine ⟨⟨⟨n,s⟩,show 1 ≤ n by omega,dvd_mul_left _ _,b⟩, Nat.le_mul_of_pos_right _ ha,
    show 2 ≤ n by omega, ?_, ?_⟩
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right s
      (Nat.le_add_right C (2*A)))) f
  · have g : A*(2*s)*scale n^2 < n := by
      rw [← mul_assoc A 2, Nat.mul_comm A 2]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right s
        (Nat.le_add_left (2*A) C))) f
    change L*↑(2*s)*(scale n : ℝ)^2 < n
    refine lt_of_le_of_lt (b := (A:ℝ)*↑(2*s)*(scale n : ℝ)^2) ?_ (by exact_mod_cast g)
    gcongr

end PolylogExtractors.Exercise.Selector

end

/-! ## Uniform selector examples with both disclosures and a proper rank bound -/

section

namespace PolylogExtractors.Exercise.Selector
open Finset Classical

theorem support_zero (k n : ℕ) : 0 < padded n k 0 := by
  have e : window n 0 (0 : Word k) = 0 := by
    funext i
    simp [window, digit]
  apply sum_pos' (fun i _ => ?_) ⟨0,mem_univ _,?_⟩
  · rw [ite_eq_left e]
    unfold fair
    positivity
  · split
    · unfold fair; positivity
    · exact le_rfl

theorem selector_applied :
    ∃ C₀ C : ℕ, 1 ≤ C₀ ∧ 1 ≤ C ∧ ∃ L : ℝ, 0 < L ∧
    (∃ σ : (i : SelectorCases C₀) → Word i.val.n → Word i.val.s,
      Program (fun z : (i : SelectorCases C₀) × Word i.val.n => z.1.val.n + z.1.val.s)
        (fun z => registers [z.1.val.n,z.1.val.s,number z.2])
        (fun z => number (σ z.1 z.2)) ∧
      ∀ N : ℕ, ∃ i : SelectorCases C₀,
        let n := i.val.n
        let s := i.val.s
        let k := C*s*scale n^2
        let p := padded n k
        N+2 ≤ s ∧ k < n ∧ L*↑(2*s)*(scale n : ℝ)^2 < n ∧ Source p k ∧
        guess p (σ i) (fun x _ => x) ≤ limit s ∧ guess p (σ i) (fun _ y => y) ≤ limit s ∧
        limit s < 1 ∧ Linked L p (σ i)) := by
  obtain ⟨C₀,C,b,c,L,d,σ,h,u⟩ := Verified.selector
  refine ⟨C₀,C,b,c,L,d,σ,u,?_⟩
  intro N
  obtain ⟨i,t,n,k,v⟩ := room C₀ C L N
  have p := padded_source k.le
  have g := bound (h i).1 p (fun _ y => y) (Or.inr rfl)
  have a := small (le_trans (Nat.le_add_left _ _) t)
  exact ⟨i,t,k,v,p,bound (h i).1 p _ (Or.inl rfl),g,a,
    linked (h i).2 (lt_of_le_of_lt g a) p (support_zero _ _) n⟩

end PolylogExtractors.Exercise.Selector

end

/-! ## Two uniform marginals of an encoded pair -/

section

namespace PolylogExtractors.Exercise.Tags
open Finset Classical

variable {A B X : Type} [Fintype A] [Fintype B] [Fintype X] [Nonempty A] [Nonempty B]

theorem margins (F : A × B → X) (a : X → A) (b : X → B)
    (u : ∀ z, a (F z) = z.1) (v : ∀ z, b (F z) = z.2) :
    let p := marginalLaw (flat univ) F
    Source p 0 ∧ (∀ x, marginalLaw p a x = 1/(Fintype.card A : ℝ)) ∧
      (∀ y, marginalLaw p b y = 1/(Fintype.card B : ℝ)) := by
  intro p
  have d := from_flat (s := (univ : Finset (A × B))) (k := 0)
    (by rw [card_univ,pow_zero]; exact Fintype.card_pos)
  have h : ∀ x, 0 ≤ p x := Net.marg_pos d.1 F
  have e : ∑ x, p x = 1 := (Net.marg_sum _ _).trans d.2.1
  have s (x : X) : p x ≤ 1 := (single_le_sum (f := p) (fun x _ => h x)
    (mem_univ x)).trans_eq e
  have n : (Fintype.card A : ℝ) ≠ 0 := by positivity
  have m : (Fintype.card B : ℝ) ≠ 0 := by positivity
  refine ⟨⟨h,e,by simpa using s⟩, ?_, ?_⟩
  · intro x
    have r := Compression.moved (flat univ) F (fun z => if a z = x then 1 else 0)
    simp only [u, mul_ite, mul_one, mul_zero] at r
    refine r.symm.trans ?_
    simp only [Fintype.sum_prod_type, flat, mem_univ, ↓reduceIte, card_univ,
      Fintype.card_prod, Nat.cast_mul]
    rw [sum_comm]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  · intro y
    have r := Compression.moved (flat univ) F (fun z => if b z = y then 1 else 0)
    simp only [v, mul_ite, mul_one, mul_zero] at r
    refine r.symm.trans ?_
    simp only [Fintype.sum_prod_type, flat, mem_univ, ↓reduceIte, card_univ,
      Fintype.card_prod, Nat.cast_mul, sum_ite_eq', sum_const, nsmul_eq_mul]
    field_simp

end PolylogExtractors.Exercise.Tags

end

/-! ## A controlled site with independent uniform address and data, and a copy of the data -/

section

namespace PolylogExtractors.Exercise.Tags
open Finset Classical

variable {e f l : ℕ}

/-- Embed the single retained tag at position zero of the pair. -/
@[expose] def first : Fin 1 ↪ Fin 2 := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩

/-- Duplicate the data, keeping the original tag first and setting the second to zero. -/
@[expose] def repeatData (z : (Fin 1 → Word e) × (Fin 1 → TagData f l)) :
    TagInput e f l 2 :=
  fun j => (if j = 0 then z.1 0 else 0, z.2 0)

/-- Distribution obtained by duplicating uniform data and retaining one uniform tag. -/
@[expose] def copies (e f l : ℕ) : TagInput e f l 2 → ℝ := marginalLaw (flat univ) repeatData

theorem slack (N : ℕ) :
    1 / ((2^N : ℕ) : ℝ) ≤ (2:ℝ)^(-((1-tagSlack)*1*(N:ℝ))) := by
  have a : (1-tagSlack)*1 ≤ 1 := by
    have : 0 ≤ tagSlack := by unfold tagSlack; positivity
    linarith
  rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← one_div, Nat.cast_pow, Nat.cast_ofNat,
    ← Real.rpow_natCast]
  exact one_div_le_one_div_of_le (by positivity)
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_of_le_one_left (by positivity) a))

theorem caps (e f l : ℕ) : TagCaps first (copies e f l) := by
  have c : Fintype.card (TagData f l) = 2^(2*f*l) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, TV.card,
      ← pow_add, ← pow_mul, two_mul]
  have h := margins (repeatData (e := e) (f := f) (l := l))
    (fun x i => (x (first i)).1) (fun x i => (x (first i)).2)
    (fun z => funext fun i => congrArg z.1 (Subsingleton.elim 0 i))
    (fun z => funext fun i => congrArg z.2 (Subsingleton.elim 0 i))
  refine ⟨h.1,fun a => ?_,fun b => ?_⟩
  · unfold copies
    rw [h.2.1 a, Fintype.card_fun, Fintype.card_fin, pow_one, TV.card, Nat.cast_one]
    exact slack _
  · unfold copies
    rw [h.2.2 b, Fintype.card_fun, Fintype.card_fin, pow_one, c, Nat.cast_one]
    exact slack _

end PolylogExtractors.Exercise.Tags

end

/-! ## A nonzero repeated-tag mask that excludes collisions on the same input law -/

section

namespace PolylogExtractors.Exercise.Tags
open Finset Classical

variable {e f l : ℕ}

/-- Complex indicator that the two coordinatewise tag sums differ. -/
@[expose] def mask (a b : Fin 2 → Word e) : ℂ := if (a+b) 0 = (a+b) 1 then 0 else 1

theorem keeps (i : Fin 2 → Word (e/2)) (a b : Fin 2 → Word e) (h : mask a b ≠ 0) :
    1 ≤ 100 * (univ.filter fun j => TagSingle i (a+b) (first j)).card := by
  have t : TagSingle i (a+b) (first 0) := by
    intro k _ v
    change (a+b) k = (a+b) 0 at v
    change k = 0
    by_contra ne
    have e : k = 1 := by omega
    exact h (by rw [mask, ite_eq_left (e ▸ v.symm)])
  have p := card_pos.mpr (show (univ.filter fun j => TagSingle i (a+b) (first j)).Nonempty
    from ⟨0, mem_filter.mpr ⟨mem_univ _, t⟩⟩)
  omega

theorem supported (z : (Fin 1 → Word e) × (Fin 1 → TagData f l)) :
    0 < copies e f l (repeatData z) := by
  have hc := Fintype.card_pos_iff.mpr (show Nonempty ((Fin 1 → Word e) ×
    (Fin 1 → TagData f l)) from ⟨z⟩)
  apply sum_pos' (fun i _ => ?_) ⟨z,mem_univ _,?_⟩
  · simp only [flat, mem_univ, ↓reduceIte, card_univ]
    positivity
  · split
    · simp only [flat, mem_univ, ↓reduceIte, card_univ]
      positivity
    · exact le_rfl

theorem two_outcomes (he : 0 < e) (f l : ℕ) :
    ∃ x y : TagInput e f l 2, 0 < copies e f l x ∧ 0 < copies e f l y ∧
      mask (fun j => (x j).1) (fun j => (x j).1) = 0 ∧
      mask (fun j => (x j).1) (fun j => (y j).1) = 1 := by
  refine ⟨repeatData (0,0),repeatData (1,0),supported _,supported _,?_,?_⟩
  · simp [mask,repeatData]
  · have b : (1:Word e) ≠ 0 := fun a => one_ne_zero (congrFun a ⟨0,he⟩)
    simp [mask,repeatData,b]

end PolylogExtractors.Exercise.Tags

end
