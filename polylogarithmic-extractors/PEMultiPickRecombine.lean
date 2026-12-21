module

public import PEMultiPickFlags

public section
noncomputable section

/-! # A high degree event forces either a poor record or a large score -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s m Q B : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {S : Finset R}

omit [Fintype I] [Fintype X] [Fintype Y] [LinearOrder R] in
theorem retained_force (W : Finset R → X → Y → ℝ) (x : X) (y : Y)
    (hc : S.card = Q) (hm : 6*m ≤ Q)
    (bound : 1/4 ≤ (2:ℝ)^S.card * ∑ U ∈ largeParts S m, W U x y ^ 2) :
    rescue W Q x y := by
  refine rescue_subset W x y hc ?_
  rw [hc] at bound
  refine bound.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)) (by positivity))
  intro U hu
  obtain ⟨sub,large⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨sub,by omega⟩

theorem Regime.force (r : Regime P M n s)
    {word : R → I} {row : R → Cuts.State (deg j)}
    {F : X → I → Word n} {L : Y → I → Word n} {x : X} {y : Y}
    (small : Q ≤ n^8) (hg : 2 + (10*scale n)*Q ≤ lostBits (deg j)*m)
    (hm : 6*m ≤ Q) (miss : blank P M s word row F L S x y)
    (full : overflow B Q p q F L x y word S)
    (left : ¬ flags P p F word row B m Q x) (right : ¬ flags P q L word row B m Q y) :
    rescue (outcome P M s word row F L p q) Q x y := by
  obtain ⟨U,sub,hc,thin⟩ := full
  have u : blank P M s word row F L U x y := fun i hi => miss i (sub hi)
  refine retained_force _ x y hc hm (r.retain (hc.trans_le small) (by rwa [hc]) u ?_ ?_)
  · exact fun e => left ⟨U,hc,fun V hv => (thin V hv).1,e⟩
  exact fun e => right ⟨U,hc,fun V hv => (thin V hv).2,e⟩

end PolylogExtractors.Mosaic.Joint

end

/-! ## Two costs of a large batch, before the union of exceptional events -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

@[expose] def threshold (a e f l : ℕ) := atomBits a (ledgerBits a e f l)
@[expose] def degreeLimit (h : ℕ) := batch (bigKeep h)

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}

omit [LinearOrder I] in
theorem Regime.few_flags (r : Regime P M n s) (g : Margins n (deg j) s (Fintype.card I) h)
    (hp : Source p 0) (hq : Source q 0)
    (F : X → I → Word n) (word : R → I) (row : R → Cuts.State (deg j))
    (size : Fintype.card R ≤ 2^(2*deg j)) :
    chance p q (fun x _ => flags P p F word row (threshold (deg j) e f l)
      (bigKeep h) (degreeLimit h) x) ≤ 1/(2:ℝ)^(2*degreeLimit h) :=
  (flags_bound hp hq r.ca r.cd word row F).trans
    (flags_cost size (g.names g.big) g.label_bits
      (le_trans (by omega : 1 ≤ 204801*h+2) g.enough) (atom_room g.twice))

theorem Regime.few_rescues (r : Regime P M n s) (g : Margins n (deg j) s (Fintype.card I) h)
    (hp : Source p 0) (hq : Source q 0)
    (F : X → I → Word n) (L : Y → I → Word n)
    (sep : ∀ i k, word i = word k → row i = row k → i = k)
    (cnt : Fintype.card R * emptyRate (deg j) s ≤ (400:ℝ)*h) :
    chance p q (fun x y => Function.Injective (F x + L y) ∧
      rescue (outcome P M s word row F L p q) (degreeLimit h) x y) ≤
      1/(2:ℝ)^(2*degreeLimit h) := by
  refine rescue_bound hp hq _ r.spec.positive.le cnt g.enough ?_
  intro U hu
  have hn := g.index.large
  refine r.moment hp hq F L sep ?_ U
    ((hu.trans g.big).trans (Nat.pow_le_pow_right (by omega) (by decide)))
  rw [Fintype.card_fun]
  exact g.functions

end PolylogExtractors.Mosaic.Joint

end

/-! ## Discard all terms above the common degree bound -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}

theorem three_small {Q h : ℕ} (hb : h+1 ≤ Q) :
    1/(2:ℝ)^(2*Q)+(1/(2:ℝ)^(2*Q)+1/(2:ℝ)^(2*Q)) ≤ 1/(2:ℝ)^(2*h) := by
  rw [← add_div,← add_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 2+2*h ≤ 2*Q by omega))
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem Regime.overflow_bound (r : Regime P M n s) (g : Margins n (deg j) s (Fintype.card I) h)
    (hp : Source p 0) (hq : Source q 0)
    (F : X → I → Word n) (L : Y → I → Word n)
    (sep : ∀ i k, word i = word k → row i = row k → i = k)
    (size : Fintype.card R ≤ 2^(2*deg j))
    (cnt : Fintype.card R * emptyRate (deg j) s ≤ (400:ℝ)*h)
    (S : X → Y → Finset R) (miss : ∀ x y, blank P M s word row F L (S x y) x y) :
    chance p q (fun x y => Function.Injective (F x + L y) ∧
      overflow (threshold (deg j) e f l) (degreeLimit h) p q F L x y word (S x y)) ≤
        1/(2:ℝ)^(2*h) := by
  have left := r.few_flags g hp hq F word row size
  have right := r.few_flags g hq hp L word row size
  rw [chance_swap] at right
  have rescueCost := r.few_rescues g hp hq F L sep cnt
  have room : h+1 ≤ degreeLimit h := le_trans (by omega : h+1 ≤ 204801*h+2) g.enough
  refine le_trans (chance_three hp hq left right rescueCost ?_) (three_small room)
  rintro x y ⟨inj,large⟩ hL hR
  have pos : 0 < bigKeep h := Nat.mul_pos (by decide) g.positive
  exact ⟨inj,r.force g.big (g.room pos) (batch_reserve _) (miss x y) large hL hR⟩

end PolylogExtractors.Mosaic.Joint

end

/-! ## The common event also enforces the total degree cutoff -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

theorem Regime.all_zeros [Fintype K] {C : ℕ} (r : Regime P M n s)
    (cost : PoolCost C) (g : Margins n (deg j) s (Fintype.card I) h)
    (hp : Source p 0) (hq : Source q 0) (F : X → I → Word n) (L : Y → I → Word n)
    (N : ℕ) :
    ∃ valid : X → Y → Prop,
      chance p q (fun x y => Function.Injective (F x + L y) ∧ ¬ valid x y) ≤ 1/(2:ℝ)^h ∧
      (∀ x y, valid x y → ¬ overflow (threshold (deg j) e f l) (degreeLimit h)
        p q F L x y Prod.fst (board (atWords (zeros P M s) F L x y))) ∧
      ∀ S : Finset (I × Cuts.State (deg j)), S.card ≤ N →
        pricedOn valid (shortCost C (deg j) e f l h N)
          (fun x y => if S ⊆ board (atWords (zeros P M s) F L x y) then 1 else 0) := by
  let R' := I × Cuts.State (deg j)
  let : LinearOrder (I × Cuts.State (deg j)) := LinearOrder.lift' toLex toLex.injective
  have sep (i t : R') : i.1 = t.1 → i.2 = t.2 → i = t := Prod.ext
  obtain ⟨size,cnt⟩ := g.total r
  obtain ⟨good,err,fit⟩ := r.short_products cost g hp hq F L sep size N
  let V (x : X) (y : Y) := board (atWords (zeros P M s) F L x y)
  have hi := r.overflow_bound g hp hq F L sep size cnt V
    (fun x y i hit => (zeros_test P M s F L x y i).mp hit)
  let safe (x : X) (y : Y) := ¬ overflow (threshold (deg j) e f l) (degreeLimit h)
    p q F L x y Prod.fst (V x y)
  refine ⟨fun x y => good x y ∧ safe x y,?_,fun _ _ h => h.2,?_⟩
  · refine le_trans (chance_mono hp hq ?_)
      ((chance_add hp hq _ _).trans ((add_le_add err hi).trans ?_))
    · rintro x y ⟨d,no⟩
      by_cases a : good x y
      · exact Or.inr ⟨d,Classical.byContradiction fun b => no ⟨a,b⟩⟩
      exact Or.inl ⟨d,a⟩
    rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      show (3:ℝ)+1 = 2^2 by norm_num,← pow_add]
    exact pow_le_pow_right₀ one_le_two (by have := g.sum; omega)
  intro S hs
  obtain ⟨A,price,eq⟩ := fit S hs
  refine ⟨A,price,fun x y h => (eq x y h.1).trans ?_⟩
  exact zeros_subset P M s F L x y S

end PolylogExtractors.Mosaic.Joint

end

/-! ## Combining the estimates for distinct word lists -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {X Y I A W : Type} [LinearOrder I] [Fintype I]
  [Fintype X] [Fintype Y] [Fintype A] [AddCommGroup A]
  {p : X → ℝ} {q : Y → ℝ} {a H L : ℕ}

/-- A solver for the distinct case is required to succeed on the event of
injectivity. Its input laws are still independent and have not been conditioned. -/
@[expose] def onDistinct (p : X → ℝ) (q : Y → ℝ)
    (σ : A → W) (f : X → I → A) (g : Y → I → A) (w : I → W) (h L : ℕ) : Prop :=
  ∃ M : X → Y → ℂ, Price L M ∧
    chance p q (fun x y => Function.Injective (f x + g y) ∧
      M x y ≠ (if ∀ i, σ ((f x + g y) i) = w i then 1 else 0)) ≤ 1/(2:ℝ)^h

theorem reduce_distinct (hp : Source p 0) (hq : Source q 0)
    (σ : A → W) (f : X → I → A) (g : Y → I → A) (w : I → W)
    (hi : Fintype.card (I → I) ≤ 2^a) (hs : Fintype.card I ≤ a)
    (solve : ∀ S : Finset I, onDistinct p q σ
      (fun x i => f x (i : S).val) (fun y i => g y (i : S).val)
      (fun i => w (i : S).val) (H+a+1) L) :
    ∃ M : X → Y → ℂ, Price (a + (a+(H+a+1)+L)) M ∧
      chance p q (fun x y =>
        M x y ≠ (if ∀ i, σ ((f x + g y) i) = w i then 1 else 0)) ≤ 1/(2:ℝ)^H := by
  let h := H+a+1
  unfold onDistinct at solve
  choose M hM using solve
  let err (S : Finset I) (x : X) (y : Y) :=
    Function.Injective (fun i : S => (f x + g y) i.val) ∧
      M S x y ≠ (if ∀ i : S, σ ((f x + g y) i.val) = w i.val then 1 else 0)
  let F (S : Finset I) (x : X) (y : Y) := compareTest p f g h w S x y * M S x y
  have hc : (univ : Finset (Finset I)).card ≤ 2^a := by
    rw [card_univ,Fintype.card_finset]
    exact Nat.pow_le_pow_right (by decide) hs
  refine ⟨fun x y => ∑ S, F S x y,Price.sum univ F hc
    (fun S _ => (compare_price hp f g h w S hi).mul (hM S).1),?_⟩
  have bound := chance_family hp hq (F := err) (S := univ) (b := 1/2^h)
    (fun S _ => (hM S).2)
  have miss := mismatch_bound hp hq f g h hi
  apply le_trans _ ((chance_add hp hq (mismatch p f g h)
    (fun x y => ∃ S ∈ univ, err S x y)).trans _)
  · refine chance_mono hp hq fun x y hn => ?_
    by_contra! good
    apply hn
    have eq : (∑ S, F S x y) =
        ∑ S, partitionTest (f x + g y) w S * M S x y :=
      sum_congr rfl fun S _ => congrArg (· * M S x y) (compare_exact good.1 w S)
    refine eq.trans (partition_sum _ _ σ (fun S => M S x y) ?_)
    refine fun S inj => ?_
    by_contra hm
    exact good.2 S (mem_univ _) ⟨inj,hm⟩
  refine le_trans (add_le_add miss (bound.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc : (_ : ℝ) ≤ (2:ℝ)^a) (by positivity)))) ?_
  unfold h
  rw [← mul_add,← two_mul,← mul_assoc,← pow_succ,← mul_div_assoc,mul_one,
    show H+a+1 = a+1+H by omega,pow_add _ (a+1)]
  exact le_of_eq (by field_simp)

end PolylogExtractors.Mosaic.Joint

end

/-! ## Simultaneous prescribed lists on the distinct-label event -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

@[expose] def packed (P : FoldLayout j e f l) (M : Engine K (deg j) e f l)
    (s v : ℕ) (z : Word n) := packRows v (emptySet P M s z)

@[expose] def chargeSum (a h B Q k : ℕ) :=
  (a+1)*h + ((2*a+1)*Q + ((a+1)*h +
    (h + 2*(B*Q + (3*(a+1)+2)*h)) + k))

theorem bound_sum {I : Type} [Fintype I] {a v B Q k h : ℕ}
    (ht : Fintype.card I ≤ h) (hv : Fintype.card I * v ≤ h) :
    sumCost I a v B Q k ≤ chargeSum a h B Q k := by
  unfold sumCost chargeSum seriesCost budget
  rw [mul_assoc _ v,mul_comm v,two_mul (B*Q+_)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hv) (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ ht)
      (Nat.add_le_add ht (Nat.add_le_add
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _)
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _)))) _) _)

@[expose] def testCost (C a e f l h : ℕ) := chargeSum a h (threshold a e f l) (degreeLimit h)
  (shortCost C a e f l h (h+degreeLimit h))

theorem Regime.packed_distinct [Fintype K] {C v : ℕ} (r : Regime P M n s)
    (cost : PoolCost C) (g : Margins n (deg j) s (Fintype.card I) h)
    (hp : Source p 0) (hq : Source q 0) (F : X → I → Word n) (L : Y → I → Word n)
    (hv : v ≤ s) (w : I → Word (v*deg j)) :
    onDistinct p q (packed P M s v) F L w h (testCost C (deg j) e f l h) := by
  have ht : Fintype.card I*s ≤ h := Nat.le_of_add_right_le g.sum
  have hi := (Nat.le_add_left _ 1).trans g.label_bits
  have v' := (Nat.mul_le_mul_left _ hv).trans ht
  have i' := (Nat.le_mul_of_pos_right (Fintype.card I)
    (le_trans (by decide) (g.index.width.trans g.low))).trans ht
  obtain ⟨good,err,safe,pool⟩ := r.all_zeros cost g hp hq F L (h+degreeLimit h)
  have fit := selection_price hp hq w hi safe
    (fun U hu => (pool U (hu.trans (Nat.add_le_add_right v' _))).agree
      (by intro x y _; split_ifs <;> rfl))
  obtain ⟨A,pr,eq⟩ := fit.mono (bound_sum i' v')
  refine ⟨A,pr,(chance_mono hp hq ?_).trans err⟩
  rintro x y ⟨inj,ne⟩
  refine ⟨inj,fun gh => ne ((eq x y gh).trans ?_)⟩
  unfold answers atWords packed zeros
  simp only [Pi.add_apply]
  split_ifs <;> rfl

end PolylogExtractors.Mosaic.Joint

end

/-! ## Passing from distinct sums to arbitrary labels -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

@[expose] def recombineCost (C a e f l H : ℕ) :=
  H + (H + (H+H+1) + testCost C a e f l (H+H+1))

theorem Margins.of_subset {a T t H : ℕ} (index : IndexRange n a)
    (width : batchScale*scale n ≤ a) (low : a ≤ s) (high : s ≤ n)
    (ht : 1 ≤ T) (hn : T ≤ n) (hh : T*s ≤ H) (cheap : H < T*n) (sub : t ≤ T) :
    Margins n a s t (H+H+1) := by
  have ha := index.width
  have base := (Nat.le_mul_of_pos_left s ht).trans hh
  refine ⟨index,width,low,high,sub.trans hn,by omega,?_,?_⟩
  · have z := (Nat.mul_le_mul_right s sub).trans hh
    omega
  have n0 := index.large
  have h1 := cheap.trans_le (Nat.mul_le_mul_right n hn)
  have h2 := Nat.mul_le_mul_left (n*n) (show 2 ≤ n by omega)
  rw [pow_succ,sq]
  omega

theorem Regime.solveSubset [Fintype K] {C v H : ℕ} (r : Regime P M n s)
    (cost : PoolCost C) (width : batchScale*scale n ≤ deg j)
    (hp : Source p 0) (hq : Source q 0) (F : X → I → Word n) (L : Y → I → Word n)
    (hv : v ≤ s) (w : I → Word (v*deg j)) (ht : 1 ≤ Fintype.card I)
    (hn : Fintype.card I ≤ n) (hh : Fintype.card I*s ≤ H) (cheap : H < Fintype.card I*n) :
    ∀ U : Finset I, onDistinct p q (packed P M s v)
      (fun x i => F x (i : U).val) (fun y i => L y (i : U).val)
      (fun i => w (i : U).val) (H+H+1) (testCost C (deg j) e f l (H+H+1)) := by
  intro U
  have sub : Fintype.card U ≤ Fintype.card I := by rw [Fintype.card_coe]; exact card_le_univ _
  exact r.packed_distinct (I := ↥U) (v := v) (h := H+H+1) cost
    (Margins.of_subset r.hk width r.low r.high ht hn hh cheap sub) hp hq
      (fun x i => F x i.val) (fun y i => L y i.val) hv (fun i => w i.val)

end PolylogExtractors.Mosaic.Joint

end
