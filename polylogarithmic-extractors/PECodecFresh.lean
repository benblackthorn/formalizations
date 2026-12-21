module

public import PECodecDice

public section
noncomputable section

/-! # Uniform independent coordinates for a crossed pair -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Machine
variable {p : Format} {B : Machine p}

namespace Regular
variable (b : B.Regular)

abbrev Point (p : Format) := Word p.r × Word p.r × p.Response
abbrev Full (p : Format) := Point p × p.Response × Coins p × Coins p

@[expose] def openPair (s : Word p.d) (w : Full p) : p.State × p.State :=
  (b.draw s w.1.1 w.1.2.1 w.1.2.2 w.2.2.1,b.draw s w.1.2.1 w.1.1 w.2.1 w.2.2.2)

@[expose] def closePair (s : Word p.d) (z : p.State × p.State) : Full p :=
  let i := B.indexAt s z.1
  let j := B.indexAt s z.2
  ((i,j,B.H j z.1.1),B.H i z.2.1,b.undo s j z.1,b.undo s i z.2)

@[expose] def exchange (s : Word p.d) : Full p ≃ p.State × p.State where
  toFun := b.openPair s
  invFun := b.closePair s
  left_inv w := by
    simp only [openPair,closePair,b.index,b.answer,b.returned]
  right_inv z := by
    simp only [openPair,closePair,b.back]

theorem event_eq (z : Word p.m) (s : Word p.d) (w : Full p) :
    B.decodeAt s (b.openPair s w).1 (b.openPair s w).2 = some z ↔
    w.2.1 = B.mate z w.1.2.2 := by
  have e (X Y : p.State) : B.answerAt s X Y = B.H (B.indexAt s Y) X.1 := rfl
  rw [decodeAt,mate_iff,e,e]
  simp only [openPair,b.index,b.answer]

@[expose] def rightPoint (B : Machine p) (z : Word p.m) (t : Point p) : Point p :=
  (t.2.1,t.1,B.mate z t.2.2)

@[expose] def sample (s : Word p.d) (t : Point p) := b.draw s t.1 t.2.1 t.2.2

@[expose] def ideal (z : Word p.m) (s : Word p.d) (F : p.State → p.State → ℝ) :=
  avg fun t : Point p =>
    avg fun x => avg fun y => F (b.sample s t x) (b.sample s (rightPoint B z t) y)

theorem ideal_scalar (z : Word p.m) (s : Word p.d) (c : ℝ) :
    b.ideal z s (fun _ _ => c) = c := by simp only [ideal,Avg.const]

end Regular
end Machine

end PolylogExtractors.SplitState

end

/-! ## The block entropy and product law of each numerical component -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

theorem Mean.ignore {X Y T : Type} [Fintype X] [Fintype Y] [Nonempty Y] (f : X → T) :
    law (fun x : X × Y => f x.1) = law f := by
  funext t
  rw [law_mass,law_mass,Avg.product]
  exact Avg.cong fun x => Avg.const (X := Y) (if f x = t then 1 else 0)

namespace Machine
variable {p : Format} {B : Machine p}

namespace Regular
variable (b : B.Regular)

@[expose] def side (s : Word p.d) (t : Point p) := law (b.sample s t)

theorem source (s : Word p.d) (t : Point p) : Source (b.side s t) 0 :=
  Mean.law_source _

theorem block_entropy (s : Word p.d) (t : Point p) :
    entropy (p := p) (b.side s t) (p.q-p.r) := by
  let U := b.fixIndex s t.1
  have inj : Function.Injective U := fun x y e =>
    (Prod.mk.inj ((b.bijective s).1 (a₁ := (t.1,x)) (a₂ := (t.1,y)) e)).2
  have e : marginalLaw (b.side s t) (block (p := p)) =
      marginalLaw (fair (p.q-p.r)) U := by
    rw [side,Mean.compose]
    have u : dice (Word (p.q-p.r)) = fair (p.q-p.r) := by
      funext i
      rw [dice,AdviceLift.even,TV.card_real]
      rfl
    rw [← u]
    exact Mean.ignore (Y := Word (p.x-p.M) × Word p.e) U
  rw [entropy,e]
  exact Ordered.image_source _ inj le_rfl

theorem product (s : Word p.d) (z : Word p.m) (F : p.State → p.State → ℝ) :
    b.ideal z s F = avg fun t =>
      mean (b.side s t) (b.side s (rightPoint B z t)) F :=
  Avg.cong fun _ => (Mean.sample _ _ _).symm

end Regular
end Machine

end PolylogExtractors.SplitState

end

/-! ## Conditioning a uniform coordinate at one point -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Mean
theorem slice {m : ℕ} {X : Type} [Fintype X] (a : Word m) (F : Word m → X → ℝ) :
    (avg fun z : Word m × X => (if z.1 = a then (2:ℝ)^m else 0) * F z.1 z.2) = avg (F a) := by
  have t : 0 < (2:ℝ)^m := by positivity
  rw [Avg.product]
  refine Eq.trans (Avg.cong fun z => Avg.cmul (if z = a then (2:ℝ)^m else 0) (F z)) ?_
  rw [avg]
  rw [TV.card_real]
  simp only [ite_mul,zero_mul,sum_ite_eq',mem_univ,↓reduceIte]
  field_simp

theorem joint {X Y : Type} [Fintype X] [Fintype Y] (F : X → Y → ℝ) :
    mean (dice X) (dice Y) F = avg fun z : X × Y => F z.1 z.2 :=
  (uniform F).trans (Avg.product (fun z : X × Y => F z.1 z.2)).symm

end Mean

end PolylogExtractors.SplitState

end

/-! ## The exact density on imposing a fixed numerical-seed constraint -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Machine
variable {p : Format} {B : Machine p}

@[expose] def density (B : Machine p) (z : Word p.m) (s : Word p.d) (X Y : p.State) : ℝ :=
  if B.decodeAt s X Y = some z then (2:ℝ)^p.M else 0

namespace Regular
variable (b : B.Regular)

theorem conditional (s : Word p.d) (z : Word p.m) (F : p.State → p.State → ℝ) :
    mean (dice p.State) (dice p.State) (fun x y => B.density z s x y * F x y) =
      b.ideal z s F := by
  let f (Z : p.State × p.State) := B.density z s Z.1 Z.2 * F Z.1 Z.2
  rw [Mean.joint,← Avg.reindex (b.exchange s) f,Avg.product]
  apply Avg.cong
  intro t
  let W (Q : p.Response) (w : Coins p × Coins p) :=
    F (b.sample s t w.1) (b.draw s t.2.1 t.1 Q w.2)
  have eq := (Mean.slice (B.mate z t.2.2) W).trans (Avg.product (W (B.mate z t.2.2)))
  refine Eq.trans ?_ eq
  apply Avg.cong
  rintro ⟨Q,w⟩
  change B.density z s (b.openPair s (t,Q,w)).1 (b.openPair s (t,Q,w)).2 *
    W Q w = _
  simp only [density,b.event_eq]

end Regular
end Machine

end PolylogExtractors.SplitState

end

/-! ## The likelihood ratio for an actual encoded message -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

private theorem uniform_fibre {X W : Type} [Fintype X] [Fintype W] {H : X → Prop}
    [DecidablePred H] (e : W ≃ {x // H x}) {m : ℕ}
    (count : Fintype.card X = Fintype.card W * 2^m) (F : X → ℝ) :
    (avg fun w => F (e w).val) = avg fun x => (if H x then (2:ℝ)^m else 0) * F x := by
  have s : (∑ w, F (e w).val) = ∑ x, if H x then F x else 0 :=
    (e.sum_comp (fun x => F x.val)).trans ((sum_subtype (univ.filter H)
      (by simp) F).symm.trans (sum_filter _ _))
  rw [avg,avg,count,s,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  simp only [ite_mul,zero_mul]
  simp_rw [← mul_ite_zero,← mul_sum]
  field_simp

namespace Machine
variable {p : Format} (B : Machine p)

theorem tape_card (p : Format) : Fintype.card (p.State × p.State) =
    Fintype.card p.Tape * 2^p.M := by
  rw [Fintype.card_prod,Fintype.card_congr p.stateBits,Fintype.card_congr p.tapeBits,
    TV.card,TV.card,← pow_add,← pow_add,p.length_eq,two_mul]

theorem honest (z : Word p.m) (F : p.State → p.State → ℝ) :
    (avg fun w => F (B.make z w).1 (B.make z w).2) =
      mean (dice p.State) (dice p.State) (fun x y => B.density z (B.key x y) x y * F x y) := by
  obtain ⟨e,g⟩ := B.exact_tape z
  rw [Mean.joint]
  exact (Avg.cong fun w => congrArg (fun q : p.State × p.State => F q.1 q.2)
    (g w).symm).trans (uniform_fibre e (tape_card p) (fun q => F q.1 q.2))

end Machine

end PolylogExtractors.SplitState

end

/-! ## Summing the comparison over all numerical keys -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Machine
variable {p : Format} {B : Machine p}

namespace Regular
variable (b : B.Regular)

theorem actual (z : Word p.m) (F : p.State → p.State → ℝ) :
    (avg fun w => F (B.make z w).1 (B.make z w).2) =
      ∑ s, b.ideal z s (fun x y => if B.key x y = s then F x y else 0) := by
  let C (s : Word p.d) (x y : p.State) :=
    B.density z s x y * (if B.key x y = s then F x y else 0)
  rw [B.honest]
  refine Eq.trans ?_ (sum_congr rfl fun s _ => b.conditional s z
    (fun x y => if B.key x y = s then F x y else 0))
  rw [← Mean.fin _ _ C]
  refine Mean.congr _ _ fun x y => ?_
  simp [C,mul_ite]

theorem subtract (z : Word p.m) (s : Word p.d) (F G : p.State → p.State → ℝ) :
    b.ideal z s (fun x y => F x y - G x y) = b.ideal z s F - b.ideal z s G := by
  simp only [ideal,Avg.sub]

theorem scale (z : Word p.m) (s : Word p.d) (c : ℝ) (F : p.State → p.State → ℝ) :
    b.ideal z s (fun x y => c * F x y) = c * b.ideal z s F := by
  simp only [ideal,Avg.cmul]

theorem real_gap (z : Word p.m) (F : p.State → p.State → ℝ) {δ : ℝ}
    (h : ∀ s, b.ideal z s (fun x y =>
      (if B.key x y = s then F x y else 0) - (1/(2:ℝ)^p.d)*F x y) ≤ δ) :
    (avg fun w => F (B.make z w).1 (B.make z w).2) - (avg fun s => b.ideal z s F) ≤
      2^p.d * δ := by
  rw [b.actual,← Bit.fair_avg,← sum_sub_distrib]
  refine (sum_le_sum (g := fun _ => δ) fun s _ => ?_).trans (le_of_eq ?_)
  · simpa only [fair,subtract,scale] using h s
  rw [sum_const,card_univ,nsmul_eq_mul,TV.card_real]

end Regular
end Machine

end PolylogExtractors.SplitState

end

/-! ## The guessed-key comparison for all transcript-dependent changes -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Machine
variable {p : Format} {B : Machine p} {h k : ℕ} {μ ν : p.State → ℝ}
variable {T : Type} [Fintype T] {c : ℕ} {H : p.State → p.State → T}

theorem all_offers
    (u : B.CheckLaw h) (w : KeyLaw (p := p) B.key h)
    (a : Source μ 0) (b : Source ν 0)
    (x : entropy (p := p) μ k) (y : entropy (p := p) ν k)
    (l : 3*p.a ≤ h) (e : 3*h+(2*h+1+p.a)+(c+p.r+p.a) ≤ k)
    (L : Budget H c c) (f g : T → Change p) (U : T → Report p.m → ℝ)
    (hu : ∀ t, unitTest (U t)) (s : Word p.d) :
    mean μ ν (fun i j =>
      (if B.key i j = s then B.watch H f g U i j else 0) -
        (1/(2:ℝ)^p.d)*B.watch H f g U i j) ≤
      (2^p.d+1)*(12*(1/(2:ℝ)^p.a)) := by
  let F := fun z i j => strike s z (B.key i j)
    (keyReport (p := p) B.key (f (H i j)) (g (H i j)) i j)
    (B.watch H f g U i j)
  have h₁ : ∀ z, mean μ ν (F z) ≤ 12*(1/(2:ℝ)^p.a) :=
    one_offer u w a b x y l e L f g U hu s
  have h₂ := sum_le_sum (s := univ) fun z _ => h₁ z
  rw [← Mean.fin,sum_const,card_univ,nsmul_eq_mul,Fintype.card_option,Nat.cast_add,
    Nat.cast_one,TV.card_real] at h₂
  exact (Mean.congr _ _ (fun i j => by simp [F,strike])).le.trans h₂

theorem count_offers {d a v : ℕ} (e : d+d+5+v ≤ a) :
    (2:ℝ)^d * ((2^d+1)*(12*(1/(2:ℝ)^a))) ≤ 1/(2:ℝ)^v := by
  have h : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
  calc
    _ ≤ (2:ℝ)^d * ((2^d+2^d)*(16*(1/(2:ℝ)^a))) := by gcongr; norm_num
    _ = 2^(d+d+5)/(2:ℝ)^a := by rw [pow_add,pow_add]; ring
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) e

theorem Regular.watch_gap {v : ℕ} (d : B.Regular) (u : B.CheckLaw h) (w : KeyLaw (p := p) B.key h)
    (l : 3*p.a ≤ h) (e : 3*h+(2*h+1+p.a)+(c+p.r+p.a) ≤ p.q-p.r) (m : p.d+p.d+5+v ≤ p.a)
    (L : Budget H c c) (f g : T → Change p) (U : T → Report p.m → ℝ) (hu : ∀ t, unitTest (U t))
    (z : Word p.m) :
    (avg fun t => B.watch H f g U (B.make z t).1 (B.make z t).2) -
      (avg fun s => d.ideal z s (B.watch H f g U)) ≤ 1/(2:ℝ)^v := by
  refine (d.real_gap _ _ ?_).trans (count_offers m)
  intro s
  rw [d.product]
  exact Avg.le fun _ => all_offers u w (d.source _ _) (d.source _ _)
    (d.block_entropy _ _) (d.block_entropy _ _) l e L f g U hu s

end Machine

end PolylogExtractors.SplitState

end

/-! ## A seeded read of a marginal, tested at its own public seed -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Read
variable {X Y : Type} [Fintype X] [Fintype Y]
  {μ : X → ℝ} {ν : Y → ℝ} {n d k m v : ℕ} {δ : ℝ}

@[expose] def good (E : Word d → X → Word m) (μ : X → ℝ) (δ : ℝ) :=
  ∀ T : Word d → Word m → ℝ, (∀ r, unitTest (T r)) →
    (avg fun r => ∑ x, μ x * (T r (E r x) - avg (T r))) ≤ δ

theorem marginal {U : X → Word n} {E : Word d → Word n → Word m}
    (s : Readout.Sound E k δ) (h : Source (marginalLaw μ U) k) :
    good (fun r x => E r (U x)) μ δ := by
  intro T ht
  have e := (TV.bounded ht).trans (s _ h)
  rw [Lengths.hash_score] at e
  refine (Avg.cong ?_).le.trans e
  exact fun r => Compression.moved μ U (fun u => T r (E r u) - avg (T r))

theorem left (μ : X → ℝ) (b : Source ν k) (F : X → ℝ) :
    mean μ ν (fun x _ => F x) = ∑ x, μ x * F x := by
  simp only [Mean.outer,← sum_mul,b.2.1,one_mul]

theorem above {E : Word d → Y → Word m} (s : good E ν δ) (a : Source μ 0)
    (T : X → Word d → Word m → ℝ) (ht : ∀ x r, unitTest (T x r)) :
    (avg fun r => mean μ ν (fun x y => T x r (E r y) - avg (T x r))) ≤ δ := by
  rw [← Mean.pull _ _ (fun x y r => T x r (E r y) - avg (T x r)),Mean.outer]
  calc
    _ ≤ ∑ x, μ x * δ := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (a.1 _)
      simpa only [Avg.sum,Avg.cmul] using s _ (ht x)
    _ = δ := by rw [← sum_mul,a.2.1,one_mul]

end Read

end PolylogExtractors.SplitState

end
