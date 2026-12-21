module

public import PECodecBudget

public section
noncomputable section

/-! # Exchanging local labels and relabelling a transcript -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

variable {X Y T U : Type} [Fintype X] [Fintype Y]
  {a b c d : ℕ} {H : X → Y → T}

namespace Budget
omit [Fintype Y] in
theorem names_comp (f : X → T) (g : T → U) :
    (names (fun x => g (f x))).card ≤ (names f).card := by
  refine le_trans (card_le_card ?_) (card_image_le (s := names f) (f := g))
  intro z hz
  obtain ⟨x,rfl⟩ := named.mp hz
  exact mem_image.mpr ⟨_,named.mpr ⟨x,rfl⟩,rfl⟩

omit [Fintype Y] in
theorem singleton (t : T) : (names (fun _ : X => t)).card ≤ 2^0 := by
  rw [pow_zero]
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨_,rfl⟩ := named.mp hx
  obtain ⟨_,rfl⟩ := named.mp hy
  rfl

theorem relabel (L : Budget H a b) {g : T → U} (e : Function.Injective g) :
    Budget (fun x y => g (H x y)) a b :=
  ⟨fun x y u v h => congrArg g (L.cross x y u v (e h)),
    fun y => (names_comp _ _).trans (L.first y),
    fun x => (names_comp _ _).trans (L.last x)⟩

theorem left {f : X → T} (e : (names f).card ≤ 2^a) :
    Budget (fun x (_ : Y) => f x) a 0 :=
  ⟨fun _ _ _ _ _ => rfl,fun _ => e,fun _ => singleton _⟩

theorem right {g : Y → T} (e : (names g).card ≤ 2^b) :
    Budget (fun (_ : X) y => g y) 0 b := (left e).turn

theorem exchange {f : X → T} {g : Y → U} (e : (names f).card ≤ 2^a)
    (h : (names g).card ≤ 2^b) : Budget (fun x y => (f x,g y)) a b :=
  ⟨fun _ _ _ _ l => Prod.ext rfl (Prod.mk.inj l).2.symm,
    fun y => (names_comp f (fun t => (t,g y))).trans e,
    fun x => (names_comp g (fun t => (f x,t))).trans h⟩

omit [Fintype Y] in
theorem labels [Fintype T] (f : X → T) (h : Fintype.card T ≤ 2^a) :
    (names f).card ≤ 2^a := (card_le_univ _).trans h

theorem local_words (f : X → Word a) (g : Y → Word b) :
    Budget (fun x y => (f x,g y)) a b :=
  exchange (labels f (TV.card _).le) (labels g (TV.card _).le)

end Budget

end PolylogExtractors.SplitState

end

/-! ## Integration over the rectangles of a transcript -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

open Boxes
namespace Budget
variable {X Y T : Type} [Fintype X] [Fintype Y] [Fintype T]
  {a b k l : ℕ} {μ : X → ℝ} {ν : Y → ℝ} {H : X → Y → T}

@[expose] def fibre (H : X → Y → T) (t : T) := univ.filter fun x => ∃ y, H x y = t
@[expose] def row (H : X → Y → T) (t : T) := (fibre H t,fibre (fun y x => H x y) t)

omit [Fintype T] in
theorem mem (L : Budget H a b) (x : X) (y : Y) (t : T) :
    x ∈ (row H t).1 ∧ y ∈ (row H t).2 ↔ H x y = t := by
  constructor
  · rintro ⟨u,v⟩
    obtain ⟨z,e⟩ := (mem_filter.mp u).2
    obtain ⟨w,g⟩ := (mem_filter.mp v).2
    exact (L.cross _ _ _ _ (e.trans g.symm)).trans e
  exact fun h => ⟨mem_filter.mpr ⟨mem_univ _,y,h⟩,mem_filter.mpr ⟨mem_univ _,x,h⟩⟩

theorem integrate (L : Budget H a b) (μ : X → ℝ) (ν : Y → ℝ) (f : X → Y → ℝ) :
    mean μ ν f = ∑ t, onBox μ ν (row H t) f := by
  have e (t : T) :
      onBox μ ν (row H t) f = ∑ x, ∑ y, if H x y = t then μ x * ν y * f x y else 0 := by
    rw [Replace.integral,← sum_product']
    have u : (row H t).1 ×ˢ (row H t).2 =
        (univ ×ˢ univ).filter fun z => H z.1 z.2 = t := by
      ext z
      rw [mem_product,L.mem,mem_filter,mem_product]
      simp
    rw [u,sum_filter]
  simp_rw [e]
  rw [← sum_comm_cycle]
  simp [mean]

theorem total (L : Budget H a b) (u : Source μ k) (v : Source ν l) :
    ∑ t, wt μ (row H t).1 * wt ν (row H t).2 = 1 := by
  simp only [← side_product,Prod.mk.eta,boxMass]
  exact (L.integrate μ ν (fun _ _ => 1)).symm.trans (Mean.const u v 1)

end Budget

end PolylogExtractors.SplitState

end

/-! ## Two bounds on the masses of transcript sides -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

open Boxes
namespace Budget
variable {X Y T : Type} [Fintype X] [Fintype Y] [Fintype T]
  {a b k l : ℕ} {μ : X → ℝ} {ν : Y → ℝ} {H : X → Y → T}

theorem charges (L : Budget H a b) (v : Source ν l) :
    ∑ t, wt ν (row H t).2 ≤ (2:ℝ)^a := by
  have c (y : Y) : ∑ t, (if ∃ x, H x y = t then ν y else 0) ≤ (2:ℝ)^a * ν y := by
    have g : univ.filter (fun t => ∃ x, H x y = t) = names (fun x => H x y) := by
      ext
      simp [named]
    rw [← sum_filter,g,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast L.first y) (v.1 y)
  simp only [row,fibre,wt,sum_filter]
  rw [sum_comm]
  refine (sum_le_sum fun y _ => c y).trans ?_
  rw [← mul_sum,v.2.1,mul_one]

omit [Fintype T] in
theorem paid {f : X → Y → ℝ} (u : Source μ k) (v : Source ν l) (s : Finset X) (t : Finset Y) :
    onBox μ ν (s,t) f =
    wt μ s * wt ν t * mean (Boxes.cond μ s) (Boxes.cond ν t) f := by
  rw [mean,restrict_box]
  by_cases e : wt μ s * wt ν t = 0
  · rw [e,zero_mul]
    apply sum_eq_zero
    intro x hx
    apply sum_eq_zero
    intro y hy
    have h : μ x * ν y ≤ wt μ s * wt ν t :=
      mul_le_mul (single_le_sum (fun i _ => u.1 i) hx)
        (single_le_sum (fun i _ => v.1 i) hy) (v.1 y) (nn u.1 _)
    rw [le_antisymm (h.trans_eq e) (mul_nonneg (u.1 _) (v.1 _)),zero_mul]
  exact (mul_div_cancel₀ _ e).symm

theorem disintegrate (L : Budget H a b) (u : Source μ k) (v : Source ν l) (f : X → Y → ℝ) :
    mean μ ν f = ∑ t,
      wt μ (row H t).1 * wt ν (row H t).2 *
      mean (Boxes.cond μ (row H t).1) (Boxes.cond ν (row H t).2) f := by
  rw [L.integrate]
  exact sum_congr rfl fun t _ => paid u v _ _

end Budget

end PolylogExtractors.SplitState

end

/-! ## Paying for small sides only on leaves with small mass -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

open Boxes
namespace Budget
variable {X Y T : Type} [Fintype X] [Fintype Y] [Fintype T]
  {a b k l : ℕ} {μ : X → ℝ} {ν : Y → ℝ} {H : X → Y → T}

private theorem bill {w z α β δ u : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z)
    (ha : 0 < α) (hb : 0 < β) (hd : 0 ≤ δ)
    (small : 0 < w → 0 < z → u ≤ 1) (good : α ≤ w → β ≤ z → u ≤ δ) :
    w*z*u ≤ w*z*δ + α*z + β*w := by
  have h := mul_nonneg hw hz
  have e := mul_nonneg h hd
  have r := mul_nonneg ha.le hz
  have s := mul_nonneg hb.le hw
  rcases hw.eq_or_lt with h₁|h₁
  · rw [← h₁,zero_mul,zero_mul,zero_mul,mul_zero,add_zero,zero_add]
    exact r
  rcases hz.eq_or_lt with h₂|h₂
  · rw [← h₂,mul_zero,zero_mul,zero_mul,mul_zero,add_zero,zero_add]
    exact s
  have h₃ := mul_le_of_le_one_right h (small h₁ h₂)
  rcases le_total α w with x|x
  · rcases le_total β z with y|y
    · exact (mul_le_mul_of_nonneg_left (good x y) h).trans
        ((le_add_of_nonneg_right r).trans (le_add_of_nonneg_right s))
    exact h₃.trans (((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right y hw)).trans
      (le_add_of_nonneg_left (add_nonneg e r)))
  exact h₃.trans ((mul_le_mul_of_nonneg_right x hz).trans
    ((le_add_of_nonneg_left e).trans (le_add_of_nonneg_right s)))

theorem bound (L : Budget H a b) (u : Source μ k) (v : Source ν l) (r : ℕ)
    {f : X → Y → ℝ} {δ : ℝ} (hd : 0 ≤ δ) (hf : ∀ x y, f x y ≤ 1)
    (good : ∀ t, 1 / (2:ℝ)^(a+r) ≤ wt μ (row H t).1 →
      1 / (2:ℝ)^(b+r) ≤ wt ν (row H t).2 →
      mean (Boxes.cond μ (row H t).1) (Boxes.cond ν (row H t).2) f ≤ δ) :
    mean μ ν f ≤ δ + 2 * (1/(2:ℝ)^r) := by
  rw [L.disintegrate u v]
  refine (sum_le_sum fun t _ =>
    bill (nn u.1 _) (nn v.1 _) (by positivity : 0 < 1 / (2:ℝ)^(a+r))
      (by positivity : 0 < 1 / (2:ℝ)^(b+r)) hd
      (fun x y => Mean.le (is_source u.1 x) (is_source v.1 y) hf) (good t)).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,L.total u v,one_mul,← mul_sum,← mul_sum]
  refine (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (L.charges v) (by positivity)))
    (mul_le_mul_of_nonneg_left (L.turn.charges u) (by positivity))).trans ?_
  rw [pow_add,pow_add]
  field_simp
  exact le_of_eq (by ring)

end Budget

end PolylogExtractors.SplitState

end

/-! ## Entropy retained by any function of one side -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

open Boxes
namespace Budget
variable {X Y T : Type} [Fintype X] [Fintype Y]
  {a b k l s : ℕ} {μ : X → ℝ} {ν : Y → ℝ} {H : X → Y → T}

omit [Fintype Y] [Fintype X] in
theorem positive {S : Finset X} (b : 1 / (2:ℝ)^s ≤ wt μ S) : 0 < wt μ S :=
  lt_of_lt_of_le (by positivity) b

omit [Fintype Y] in
theorem loss {m : ℕ} {U : X → Word m} (u : Source μ 0)
    (h : Source (marginalLaw μ U) k) {S : Finset X}
    (p : 1 / (2:ℝ)^s ≤ wt μ S) (e : l+s ≤ k) :
    Source (marginalLaw (Boxes.cond μ S) U) l :=
  Folded.label_source u p (fun _ _ => h.2.2 _) (by omega)

end Budget
end PolylogExtractors.SplitState

end

/-! ## Agreement on a positive transcript -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
open Boxes
namespace Budget
variable {X Y T : Type} [Fintype X] [Fintype Y]
  {a b k l s : ℕ} {μ : X → ℝ} {ν : Y → ℝ} {H : X → Y → T}

theorem on_leaf (L : Budget H a b) (μ : X → ℝ) (ν : Y → ℝ) (t : T)
    {f g : X → Y → ℝ} (e : ∀ x y, H x y = t → f x y = g x y) :
    mean (Boxes.cond μ (row H t).1) (Boxes.cond ν (row H t).2) f =
      mean (Boxes.cond μ (row H t).1) (Boxes.cond ν (row H t).2) g := by
  rw [mean,mean,restrict_box,restrict_box]
  apply congrArg (· / (wt μ (row H t).1 * wt ν (row H t).2))
  unfold onBox
  exact sum_congr rfl fun x hx => sum_congr rfl fun y hy =>
    congrArg (μ x * ν y * ·) (e x y ((L.mem _ _ _).mp ⟨hx,hy⟩))

end Budget

end PolylogExtractors.SplitState

end

/-! ## One-sided tests retaining a changed evaluation -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Exposed
variable {p : Seed} {G : Word p.n → Word p.d} {μ ν : Word p.n → ℝ}
  (hg : p.joint G) (a : Source μ p.k) (b : Source ν p.k)

theorem constant (s P t : ℕ) : ProductTest (X := Word p.n) (Y := Word p.n)
    (fun _ _ => 1) s P t :=
  ⟨0,Nat.zero_le _,fun _ _ _ => 1,fun i => Fin.elim0 i,fun _ _ => by simp⟩

include hg a b

theorem fair_test (l : Word p.n → Prop) (T : Word p.n → Word p.d → ℝ)
    (ht : ∀ y z, 0 ≤ T y z ∧ T y z ≤ 1) :
    mean μ ν (fun x y => if l x then T y (G (x+y)) - avg (T y) else 0) ≤ 1/(2:ℝ)^p.a := by
  let w (x : Word p.n) : ℝ := if l x then 1 else 0
  have hw : Weight w := fun x => by unfold w; split <;> norm_num
  let f : Changes p.n 0 := fun _ => id
  have d (x y) : distinct f f x y := fun i => Fin.elim0 i
  have t : TV.score μ ν
      (fun x y => (if distinct f f x y then 1 else 0) * w x)
      (fun x y => (y,other G f f x y)) (fun x y => G (x+y))
      (fun u z => T u.1 z) ≤ 1/(2:ℝ)^p.a :=
    (TV.bounded (fun u z => ht u.1 z)).trans
      (hg μ ν a b 0 (Nat.zero_le _) f f _ w (constant (p := p) _ _ _) hw).1
  simpa only [mean,TV.score,ite_eq_left (d _ _),one_mul,w,mul_ite,ite_mul,mul_one,
    mul_zero,zero_mul] using t

theorem changed_test (hr : 1 ≤ p.R) (L R : Word p.n → Word p.n)
    (T : Word p.n → Word p.d → Word p.d → ℝ)
    (ht : ∀ y u z, 0 ≤ T y u z ∧ T y u z ≤ 1) :
    mean μ ν (fun x y => if L x + R y ≠ x+y then
      T y (G (L x + R y)) (G (x+y)) - avg (T y (G (L x + R y))) else 0) ≤ 1/(2:ℝ)^p.a := by
  let f : Changes p.n 1 := fun _ => L
  let g : Changes p.n 1 := fun _ => R
  have d (x y) : distinct f g x y ↔ L x + R y ≠ x+y := ⟨fun h => h 0,fun h _ => h⟩
  have hw : Weight (fun _ : Word p.n => 1) := fun _ => by norm_num
  have t : TV.score μ ν
      (fun x y => (if distinct f g x y then 1 else 0) * 1)
      (fun x y => (y,other G f g x y)) (fun x y => G (x+y))
      (fun u z => T u.1 (u.2 0) z) ≤ 1/(2:ℝ)^p.a :=
    (TV.bounded (fun u z => ht u.1 (u.2 0) z)).trans
      (hg μ ν a b 1 hr f g _ _ (constant (p := p) _ _ _) hw).1
  simpa only [mean,TV.score,d,mul_ite,ite_mul,mul_one,mul_zero,zero_mul,other,changed,f,g] using t

end Exposed

end PolylogExtractors.SplitState

end

/-! ## The unchanged marker in a pair of disjoint coordinate blocks -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Exposed
variable {p : Seed} {G : Word p.n → Word p.d} {q : ℕ}
  {μ ν : Word q → ℝ} {L R : Word q → Word p.n}

theorem transported
    (f : Word p.n → Word p.n → ℝ) {ε : ℝ}
    (h : mean (marginalLaw μ L) (marginalLaw ν R) f ≤ ε) :
    mean μ ν (fun x y => f (L x) (R y)) ≤ ε := by
  rw [Mean.move μ ν L (fun u y => f u (R y)),Mean.swap,Mean.move ν _ R (fun v u => f u v),
    Mean.swap]
  exact h

@[expose] def mark {m : ℕ} (H : Word q → Word q → Word m)
    (f g : Word q → Word q) (x y : Word q) :=
  if f x = x ∧ g y = y then none else some (H (f x) (g y))

theorem marker (hg : p.joint G) (hr : 1 ≤ p.R) (a : Source μ p.k) (b : Source ν p.k)
    (i : Function.Injective L) (j : Function.Injective R)
    (h : ∀ x y z t, L x + R y = L z + R t → x = z ∧ y = t)
    (f g : Word q → Word q)
    (T : Word q → Option (Word p.d) → Word p.d → ℝ)
    (ht : ∀ y d z, 0 ≤ T y d z ∧ T y d z ≤ 1) :
    let F := fun x y => G (L x + R y)
    mean μ ν (fun x y => T y (mark F f g x y) (F x y) - avg (T y (mark F f g x y))) ≤
      2*(1/(2:ℝ)^p.a) := by
  have a' := Lengths.forward a i
  have b' := Lengths.forward b j
  let l := Function.invFun L
  let r := Function.invFun R
  have li (x) : l (L x) = x := Function.leftInverse_invFun i x
  have ri (y) : r (R y) = y := Function.leftInverse_invFun j y
  let t₀ (y : Word p.n) (z : Word p.d) := if g (r y) = r y then T (r y) none z else 0
  have e₀ : ∀ y z, 0 ≤ t₀ y z ∧ t₀ y z ≤ 1 := by
    intro y z
    unfold t₀
    split
    · exact ht _ _ _
    norm_num
  have d₀ := fair_test hg a' b' (fun x => f (l x) = l x) t₀ e₀
  have d₁ := changed_test hg a' b' hr (fun x => L (f (l x))) (fun y => R (g (r y)))
    (fun y u z => T (r y) (some u) z) (fun _ _ _ => ht _ _ _)
  have t := add_le_add d₀ d₁
  rw [← Mean.add,← two_mul] at t
  refine le_trans (le_of_eq ?_) (transported _ t)
  refine Mean.congr _ _ fun x y => ?_
  simp only [mark,t₀,li,ri]
  by_cases s : f x = x ∧ g y = y
  · simp [s.1,s.2]
  have g₁ : L (f x) + R (g y) ≠ L x + R y := fun e => s (h _ _ _ _ e)
  rw [ite_eq_right s,ite_eq_left g₁]
  by_cases u : f x = x
  · have v : g y ≠ y := fun e => s ⟨u,e⟩
    simp [u,v,Avg.czero]
  simp [u]

end Exposed

end PolylogExtractors.SplitState

end
