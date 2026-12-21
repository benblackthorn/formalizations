module

public import PECodecKeyLaw

public section
noncomputable section

/-! # Testing a numerical key and one prescribed report of the changed key -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

@[expose] def strike {d : ℕ} (s : Word d) (z : Option (Word d)) (k : Word d)
    (m : Option (Word d)) (t : ℝ) :=
  if m = z then (if k = s then t else 0) - (1/(2:ℝ)^d)*t else 0

theorem strike_le {d : ℕ} (s : Word d) (z : Option (Word d)) (k : Word d) (m : Option (Word d))
    {t : ℝ} (a : 0 ≤ t) (b : t ≤ 1) : strike s z k m t ≤ 1 := by
  have e : 0 ≤ (1/(2:ℝ)^d)*t := by positivity
  unfold strike
  split
  · exact (sub_le_self _ e).trans (by split <;> first | exact b | norm_num)
  norm_num

theorem strike_move {d : ℕ} (s : Word d) (z : Option (Word d)) (k : Word d) (m : Option (Word d))
    {t u : ℝ} (a : 0 ≤ t ∧ t ≤ 1) (b : 0 ≤ u ∧ u ≤ 1) :
    strike s z k m t ≤ strike s z k m u + 1 := by
  have h : 1 / (2:ℝ)^d ≤ 1 := div_le_self (by norm_num)
    (one_le_pow₀ (by norm_num))
  have e : 0 ≤ (1/(2:ℝ)^d) := by positivity
  unfold strike
  split
  · split <;> nlinarith only [a,b,e,h]
  norm_num

namespace KeyLaw
variable {p : Format} {K : SeedMap p} {h : ℕ} {μ ν : p.State → ℝ}

theorem retain (law : KeyRight (p := p) K h) (a : Source μ 0) (b : Source ν 0)
    (u : entropy (p := p) μ (3*h)) (v : entropy (p := p) ν (3*h))
    (f g : Change p) (s : Word p.d) (z : Option (Word p.d)) (F : p.State → ℝ)
    (hf : ∀ y, 0 ≤ F y ∧ F y ≤ 1) :
    mean μ ν (fun x y => strike s z (K x y) (keyReport (p := p) K f g x y) (F y)) ≤
      4*(1/(2:ℝ)^p.a) := by
  let T (_y : p.State) (m : Option (Word p.d)) (k : Word p.d) :=
    if m = z then (if k = s then F _y else 0) else 0
  have ht : ∀ y m k, 0 ≤ T y m k ∧ T y m k ≤ 1 := by
    intro y m k
    unfold T
    split_ifs <;> first | exact hf y | norm_num
  refine (Mean.congr _ _ ?_).le.trans (law μ ν a b u v f g T ht)
  intro x y
  by_cases d : keyReport (p := p) K f g x y = z
  · simp only [strike,T,ite_eq_left d]
    congr 1
    simp only [avg,TV.card_real,sum_ite_eq',mem_univ,↓reduceIte]
    ring
  simp [strike,T,d,Avg.czero]

end KeyLaw

end PolylogExtractors.SplitState

end

/-! ## Either retained state may be chosen on a transcript leaf -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

@[expose] def unitTest {X : Type} (F : X → ℝ) := ∀ x, 0 ≤ F x ∧ F x ≤ 1

@[expose] def LeafTest {X Y T : Type} (H : X → Y → T) (F : X → Y → ℝ) :=
  ∀ t, (∃ u : X → ℝ, unitTest u ∧ ∀ x y, H x y = t → F x y = u x) ∨
        ∃ v : Y → ℝ, unitTest v ∧ ∀ x y, H x y = t → F x y = v y

namespace KeyLaw
variable {p : Format} {K : SeedMap p} {h : ℕ} {μ ν : p.State → ℝ}

theorem retain_left (law : KeyLaw (p := p) K h) (a : Source μ 0) (b : Source ν 0)
    (u : entropy (p := p) μ (3*h)) (v : entropy (p := p) ν (3*h))
    (f g : Change p) (s : Word p.d) (z : Option (Word p.d)) (F : p.State → ℝ)
    (hf : unitTest F) :
    mean μ ν (fun x y => strike s z (K x y) (keyReport (p := p) K f g x y) (F x)) ≤
      4*(1/(2:ℝ)^p.a) := by
  rw [Mean.swap]
  refine (Mean.congr _ _ ?_).le.trans (retain law.left b a v u g f s z F hf)
  intro y x
  simp only [keyReport,and_comm]

theorem leaf {T : Type} [Fintype T] {c k : ℕ} {H : p.State → p.State → T}
    (law : KeyLaw (p := p) K h) (a : Source μ 0) (b : Source ν 0)
    (u : entropy (p := p) μ k) (v : entropy (p := p) ν k)
    (f g : Change p) (s : Word p.d) (z : Option (Word p.d)) (F : p.State → p.State → ℝ)
    (hf : ∀ x y, 0 ≤ F x y ∧ F x y ≤ 1)
    (cst : Budget H c c) (w : 3*h+(c+p.a) ≤ k) (localTest : LeafTest H F) :
    mean μ ν (fun x y => strike s z (K x y) (keyReport (p := p) K f g x y) (F x y)) ≤
      6*(1/(2:ℝ)^p.a) := by
  rw [show (6:ℝ) = 4+2 by norm_num,add_mul]
  apply cst.bound a b p.a (by positivity) (fun x y => strike_le _ _ _ _ (hf _ _).1 (hf _ _).2)
  intro t e₁ e₂
  have r₁ := Boxes.is_source a.1 (Budget.positive e₁)
  have r₂ := Boxes.is_source b.1 (Budget.positive e₂)
  have u' := Budget.loss a u e₁ w
  have v' := Budget.loss b v e₂ w
  rcases localTest t with ⟨W,tW,ok⟩|⟨W,tW,ok⟩
  · refine (cst.on_leaf _ _ t ?_).le.trans (law.retain_left r₁ r₂ u' v' f g s z W tW)
    intro x y e
    rw [ok x y e]
  refine (cst.on_leaf _ _ t ?_).le.trans (retain law.right r₁ r₂ u' v' f g s z W tW)
  intro x y e
  rw [ok x y e]

end KeyLaw

end PolylogExtractors.SplitState

end

/-! ## An exact target for a prefix of the short seed -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Exposed
variable {q a d h : ℕ} {F : Word q → Word q → Word d}
  {μ ν : Word q → ℝ}

theorem prefix_mass (ha : a ≤ d) (w : Word a) :
    (avg fun z : Word d => if window a 0 z = w then (1:ℝ) else 0) = 1 / (2:ℝ)^a := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [← Grid.append_avg]
  simp only [Lengths.appended,Avg.const]
  simp [avg]

theorem Holds.point (ok : Holds F h (16*a)) (p : Source μ h) (s : Source ν h)
    (ha : 1 ≤ a) (l : a ≤ d) (w : Word a) :
    mean μ ν (fun x y => if window a 0 (F x y) = w then (1:ℝ) else 0) ≤
      2*(1/(2:ℝ)^a) := by
  let test := fun (_ : Word q) (_ : Option (Word d)) (z : Word d) =>
    if window a 0 z = w then (1:ℝ) else 0
  have ht : ∀ y m z, 0 ≤ test y m z ∧ test y m z ≤ 1 := by
    intro y m z
    unfold test
    split <;> norm_num
  have d₁ := ok μ ν p s id id test ht
  unfold test at d₁
  rw [Mean.sub] at d₁
  have g : 2*(1/(2:ℝ)^(16*a)) ≤ 1/(2:ℝ)^a := by
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_succ']
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  simp only [prefix_mass l,Mean.const p s] at d₁
  rw [two_mul]
  exact sub_le_iff_le_add.mp (d₁.trans g)

end Exposed

end PolylogExtractors.SplitState

end

/-! ## A product of two restricted subprobabilities -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

open Boxes

namespace Mean
variable {X Y : Type} [Fintype X] [Fintype Y] {μ : X → ℝ} {ν : Y → ℝ}
  {a b r : ℕ} {f : X → Y → ℝ} {δ : ℝ}

theorem box_le (p : Source μ a) (q : Source ν b) (s : Finset X) (t : Finset Y)
    (hf : ∀ x y, f x y ≤ 1) : onBox μ ν (s,t) f ≤ wt μ s * wt ν t := by
  rw [← side_product,boxMass]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (hf x y) (mul_nonneg (p.1 x) (q.1 y))

theorem box_unit (p : Source μ a) (s : Finset X) : wt μ s ≤ 1 :=
  (up p.1 (subset_univ _)).trans_eq p.2.1

theorem restricted (p : Source μ a) (q : Source ν b) (s : Finset X) (t : Finset Y)
    (hf : ∀ x y, f x y ≤ 1) (hd : 1/(2:ℝ)^r ≤ δ)
    (h : 1/(2:ℝ)^r ≤ wt μ s → 1/(2:ℝ)^r ≤ wt ν t →
      mean (Boxes.cond μ s) (Boxes.cond ν t) f ≤ δ) :
    onBox μ ν (s,t) f ≤ δ := by
  rcases le_total (wt μ s) (1/(2:ℝ)^r) with x|x
  · exact (box_le p q s t hf).trans
      ((mul_le_of_le_one_right (nn p.1 _) (box_unit q t)).trans (x.trans hd))
  rcases le_total (wt ν t) (1/(2:ℝ)^r) with y|y
  · exact (box_le p q s t hf).trans
      ((mul_le_of_le_one_left (nn q.1 _) (box_unit p s)).trans (y.trans hd))
  rw [Budget.paid p q]
  exact (mul_le_mul_of_nonneg_left (h x y) (mul_nonneg (nn p.1 _) (nn q.1 _))).trans
    (mul_le_of_le_one_left (le_trans (by positivity) hd)
      ((mul_le_of_le_one_left (nn q.1 _) (box_unit p s)).trans (box_unit q t)))

theorem on_set (μ : X → ℝ) (ν : Y → ℝ) (s : Finset X) (t : Finset Y) (f : X → Y → ℝ) :
    mean μ ν (fun x y => if x ∈ s ∧ y ∈ t then f x y else 0) = onBox μ ν (s,t) f := by
  rw [Replace.integral,mean,← sum_product']
  have e : s ×ˢ t = (univ ×ˢ univ).filter fun z => z.1 ∈ s ∧ z.2 ∈ t := by
    ext
    simp
  rw [e,sum_filter]
  simp only [mul_ite,mul_zero]

end Mean

end PolylogExtractors.SplitState

end

/-! ## How splitting off the check bits affects entropy -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Machine
open Boxes
variable {p : Format} {h : ℕ} {B : Machine p}

@[expose] def pass (B : Machine p) (P Q : p.Response) : ℝ :=
  if B.test P Q = none then 0 else 1

theorem pass_le (B : Machine p) (P Q : p.Response) : B.pass P Q ≤ 1 := by
  rw [pass]
  split <;> norm_num

theorem pass_nonneg (B : Machine p) (P Q : p.Response) : 0 ≤ B.pass P Q := by
  rw [pass]
  split <;> norm_num

theorem accepts (B : Machine p) (P Q : p.Response) :
    B.pass P Q = if B.check (body P) (body Q) = tag P + tag Q then 1 else 0 := by
  rw [pass,test]
  by_cases e : tag P+tag Q = B.check (body P) (body Q)
  · simp [e]
  simp [e,Ne.symm e]

@[expose] def CheckLaw (B : Machine p) (h : ℕ) :=
  ∀ μ ν : p.Response → ℝ, Source μ (h+2*p.a) → Source ν (h+2*p.a) →
    mean μ ν B.pass ≤ 4 * (1/(2:ℝ)^p.a)

theorem body_light {μ : p.Response → ℝ} (s : Source μ (h+2*p.a))
    {t : Word p.a} {S : Finset p.Response} (u : ∀ x ∈ S, tag x = t)
    (w : 1/(2:ℝ)^(p.a+p.a) ≤ wt μ S) :
    Source (marginalLaw (Boxes.cond μ S) (body (p := p))) h := by
  have d := Folded.input_source (a := h) s w (by omega)
  refine ⟨Net.marg_pos d.1 _,(Net.marg_sum _ _).trans d.2.1,fun z => ?_⟩
  let r : p.Response := Fin.append z t
  rw [marginalLaw,sum_eq_single r]
  · split
    · exact d.2.2 _
    positivity
  · intro x _ ne
    split
    next e =>
      have g : x ∉ S := fun m => ne ((put x).symm.trans (congrArg₂ Fin.append e (u x m)))
      exact ite_eq_right g
    rfl
  simp

end Machine

end PolylogExtractors.SplitState

end

/-! ## Witnesses on each side of a transcript -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Budget
variable {X Y T : Type} [Fintype X] [Fintype Y] {H : X → Y → T} {t : T}

theorem seenLeft {x : X} (h : x ∈ (row H t).1) : ∃ y, H x y = t :=
  (mem_filter.mp h).2

theorem seenRight {y : Y} (h : y ∈ (row H t).2) : ∃ x, H x y = t :=
  (mem_filter.mp h).2

end Budget

end PolylogExtractors.SplitState

end

/-! ## The check rejects two independent diffuse answers -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

theorem Mean.move₂ {X Y T S : Type} [Fintype X] [Fintype Y] [Fintype T] [Fintype S]
    (μ : X → ℝ) (ν : Y → ℝ) (P : X → T) (Q : Y → S) (f : T → S → ℝ) :
    mean μ ν (fun x y => f (P x) (Q y)) = mean (marginalLaw μ P) (marginalLaw ν Q) f := by
  rw [Mean.move μ ν P (fun u y => f u (Q y)),Mean.swap,Mean.move ν _ Q (fun v u => f u v),
    Mean.swap]

namespace Machine
open Boxes
variable {p : Format} {h : ℕ} {B : Machine p}

theorem check_ok {d : ℕ} {F : Word p.m → Word p.m → Word d}
    (ok : Exposed.Holds F h (16*p.a)) (a : 1 ≤ p.a) (l : p.a ≤ d)
    (c : ∀ x y, B.check x y = window p.a 0 (F x y)) : B.CheckLaw h := by
  intro μ ν u v
  have L := Budget.local_words (tag (p := p)) (tag (p := p))
  rw [show (4:ℝ) = 2+2 by norm_num, add_mul]
  apply L.bound u v p.a (by positivity) B.pass_le
  intro t e₁ e₂
  have x := body_light (t := t.1) u (fun z hz => by
    obtain ⟨_,eq⟩ := Budget.seenLeft hz
    exact (Prod.mk.inj eq).1) e₁
  have y := body_light (t := t.2) v (fun z hz => by
    obtain ⟨_,eq⟩ := Budget.seenRight hz
    exact (Prod.mk.inj eq).2) e₂
  let H (x y : Word p.m) := if window p.a 0 (F x y) = t.1+t.2 then (1:ℝ) else 0
  have b := (Mean.move₂ (Boxes.cond μ (Budget.row _ t).1) (Boxes.cond ν (Budget.row _ t).2)
    (body (p := p)) (body (p := p)) H).le.trans (ok.point x y a l (t.1+t.2))
  refine (L.on_leaf _ _ t ?_).le.trans b
  intro P Q e
  rw [B.accepts,c]
  unfold H
  rw [← e]

end Machine

end PolylogExtractors.SplitState

end

/-! ## Restriction to two subprobabilities of light answers -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Machine
open Boxes
variable {p : Format} {h : ℕ} {B : Machine p}

theorem CheckLaw.rare {X Y : Type} [Fintype X] [Fintype Y]
    {μ : X → ℝ} {ν : Y → ℝ} {s : Finset X} {t : Finset Y}
    {P : X → p.Response} {Q : Y → p.Response} {r : ℕ}
    (ok : B.CheckLaw h) (u : Source μ 0) (v : Source ν 0)
    (x : Replace.Light μ s P r) (y : Replace.Light ν t Q r)
    (e : h+3*p.a ≤ r) :
    mean μ ν (fun i j => if i ∈ s ∧ j ∈ t then B.pass (P i) (Q j) else 0) ≤
      4*(1/(2:ℝ)^p.a) := by
  rw [Mean.on_set μ ν s t (fun i j => B.pass (P i) (Q j))]
  refine Mean.restricted u v s t (fun _ _ => B.pass_le _ _)
    (r := p.a) (le_mul_of_one_le_left (by positivity) (by norm_num)) ?_
  intro w z
  rw [Mean.move₂ _ _ P Q B.pass]
  exact ok _ _ (Folded.label_source u w x (by omega)) (Folded.label_source v z y (by omega))

end Machine

end PolylogExtractors.SplitState

end
