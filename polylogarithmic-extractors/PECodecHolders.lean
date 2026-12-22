module

public import PECodecHash

public section
noncomputable section

/-! # A prescribed short-label collision under the unconditioned law -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Bucket
variable {X : Type} [Fintype X] {μ : X → ℝ} {m k z : ℕ} {P : X → Word m}

/-- Indicator that P takes value u and its marginal mass is at most 2^−z. -/
@[expose] def price (μ : X → ℝ) (P : X → Word m) (z : ℕ) (u : Word m) (x : X) : ℝ :=
  if x ∈ Heavy.rest μ P z ∧ P x = u then 1 else 0

theorem charged (a : Source μ 0) (P : X → Word m) (z : ℕ) (u : Word m) :
    ∑ x, μ x * price μ P z u x ≤ 1/(2:ℝ)^z := by
  by_cases h : ∃ x ∈ Heavy.rest μ P z, P x = u
  · obtain ⟨x,e,rfl⟩ := h
    refine le_trans ?_ (Heavy.light μ P z x e)
    unfold marginalLaw price
    apply sum_le_sum
    intro i _
    by_cases g : P i = P x
    · simp only [g, and_true,↓reduceIte]
      split <;> simp [a.1]
    simp [g]
  push Not at h
  have e : ∀ x, price μ P z u x = 0 :=
    fun x => ite_eq_right (fun hx => h _ hx.1 hx.2)
  simp only [e,mul_zero,sum_const_zero]
  positivity

private abbrev natural {I : Type} [Fintype I] (z : ℕ) : Fintype (I → Word z) := inferInstance

theorem clash {I : Type} [Fintype I] (i j : I) (d : Decidable (i=j))
    (a : Fintype (I → Word z)) :
    @avg _ a (fun w : I → Word z => if w i = w j then (1:ℝ) else 0) ≤
      @ite ℝ (i=j) d 1 0 + 1/2^z := by
  have e : a = natural z := Subsingleton.elim _ _
  have b : d = Classical.propDecidable _ := Subsingleton.elim _ _
  subst a d
  exact collision i j

theorem cover (μ : X → ℝ) (P : X → Word m) (z : ℕ) (V : Finset (Word m)) (x : X) :
    (avg fun g : Key m z => hit μ P g V x) ≤
      ∑ u ∈ V, (price μ P z u x + 1/(2:ℝ)^z) := by
  refine (Avg.mono fun g => one μ P g V x).trans ?_
  rw [Avg.sum]
  apply sum_le_sum
  intro u _
  by_cases h : x ∈ Heavy.rest μ P z
  · simp only [price,h,true_and,↓reduceIte]
    exact clash (P x) u _ _
  simp only [price,h,false_and,↓reduceIte,Avg.czero,zero_add]
  positivity

end Bucket

end PolylogExtractors.SplitState

end

/-! ## The cost of testing a bounded list of unlikely values -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Bucket
variable {X : Type} [Fintype X] {μ : X → ℝ} {m k z : ℕ} {P : X → Word m}

theorem all (a : Source μ 0) (P : X → Word m) (V : Finset (Word m))
    {v : ℕ} (b : V.card ≤ 2^k) (e : k+1+v ≤ z) :
    ∑ x, μ x * (avg fun g : Key m z => hit μ P g V x) ≤ 1/(2:ℝ)^v := by
  have t (u : Word m) :
      (∑ x, μ x * (price μ P z u x + 1/(2:ℝ)^z)) ≤ 2/(2:ℝ)^z := by
    simp only [mul_add,sum_add_distrib,← sum_mul,a.2.1,one_mul]
    exact (add_le_add (charged a P z u) le_rfl).trans_eq (by ring)
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (cover μ P z V x) (a.1 x)).trans ?_
  simp only [mul_sum]
  rw [sum_comm]
  refine (sum_le_sum (s := V) fun u _ => t u).trans ?_
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show (V.card:ℝ) ≤ 2^k by exact_mod_cast b)
      (by norm_num : (0:ℝ) ≤ 2)) (by positivity : 0 ≤ (2:ℝ)^v)).trans ?_
  rw [← pow_succ,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) e

theorem names_token (μ : X → ℝ) (P : X → Word m) (g : Key m z) :
    (names (token μ P g)).card ≤ 2^(z+1) := by
  refine Budget.labels _ ?_
  rw [Fintype.card_option,TV.card,pow_succ]
  have : 0 < (2:ℕ)^z := by positivity
  omega

end Bucket

end PolylogExtractors.SplitState

end

/-! ## A hash test retains the opposite state -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

variable {T : Type} [Fintype T] {c : ℕ} {H : p.State → p.State → T} {F : Probe p}

namespace Trap
open Bucket Budget
variable {z r : ℕ} (H : p.State → p.State → T) (P : T → p.State → Word m)
  (V : Word p.d → T → p.State → Finset (Word m))

/-- Uniform law on compatible first states, reverting to all states for an impossible transcript. -/
@[expose] def initial (t : T) := inside (dice p.State) (fibre H t)

/-- Test whether a light first value shares a bucket with any second-side candidate. -/
@[expose] def inspect (g : Key m z) : Probe p := fun s x y =>
  hit (initial (p := p) H (H x y)) (P (H x y)) g (V s (H x y) y) x

/-- Append the first side's bucket token to the original transcript. -/
@[expose] def extend (g : Key m z) (x y : p.State) :=
  (H x y,token (initial (p := p) H (H x y)) (P (H x y)) g x)

variable {H}

omit [Fintype T] in
theorem cost (L : Budget H c c) (g : Key m z) :
    Budget (extend (p := p) H P g) (c+(z+1)) (c+(z+1)) := by
  refine L.thenRead (g := fun t x _ => token (initial (p := p) H t) (P t) g x) (fun _ => ?_)
  exact (Budget.left (names_token _ _ _)).relax le_rfl (Nat.zero_le _)

omit [Fintype T] in
theorem retained (g : Key m z) : Local (p := p) (extend H P g) (inspect H P V g) := by
  rintro ⟨t,u⟩
  right
  refine ⟨fun s y => if u ∈ (V s t y).image (some ∘ g) then 1 else 0,?_,?_⟩
  · intro s y
    dsimp
    split <;> norm_num
  intro x y e s
  obtain ⟨a,b⟩ := Prod.mk.inj e
  subst t u
  rfl

end Trap
end Machine

end PolylogExtractors.SplitState

end

/-! ## The averaged hash test under independent states -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

variable {T : Type} [Fintype T] {c : ℕ} {H : p.State → p.State → T} {F : Probe p}

namespace Trap
open Bucket Budget
variable {z r : ℕ} (H : p.State → p.State → T) (P : T → p.State → Word m)
  (V : Word p.d → T → p.State → Finset (Word m))

/-- Average the candidate collision test over all maps to z-bit buckets. -/
@[expose] def test (z : ℕ) : Probe p := fun s x y =>
  avg fun g : Key m z => inspect H P V g s x y

omit [Fintype T] in
theorem power {s : Word p.d} {x y : p.State}
    (a : x ∈ Heavy.rest (initial (p := p) H (H x y)) (P (H x y)) z)
    (b : P (H x y) x ∈ V s (H x y) y) :
    test H P V z s x y = 1 :=
  (Avg.cong fun g => found _ _ g a b).trans (Avg.const _)

omit [Fintype T] in
theorem nonneg (z : ℕ) (s : Word p.d) (x y : p.State) : 0 ≤ test H P V z s x y :=
  Avg.nonneg fun _ => (signal _ _ _ _ _).1

variable {H}
theorem tiny (L : Budget H c c) (b : ∀ s t y, (V s t y).card ≤ 2^r)
    (e : r+1+v ≤ z) : baseProbe (p := p) (test H P V z) ≤ 1/(2:ℝ)^v := by
  have a := Mean.dice_source p.State
  refine Avg.le fun s => L.each a a ?_
  intro t
  let M := initial (p := p) H t
  let N := inside (dice p.State) (row H t).2
  let f (x y : p.State) := avg fun g : Key m z => hit M (P t) g (V s t y) x
  refine ⟨f,?_,?_⟩
  · intro x y u
    simp only [test,inspect,u,f,M]
  change mean M N f ≤ _
  rw [Mean.swap,Mean.outer]
  have u : Source M 0 := inside_source a _
  have w : Source N 0 := inside_source a _
  refine (sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (Bucket.all u (P t) _ (b s t y) e) (w.1 y)).trans_eq ?_
  rw [← sum_mul,w.2.1,one_mul]

end Trap
end Machine

end PolylogExtractors.SplitState

end

/-! ## Linear operations on tests of the ideal law -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

variable {T : Type} [Fintype T] {c : ℕ} {H : p.State → p.State → T} {F : Probe p}

variable {I : Type} [Fintype I]

/-- Exchange the states supplied to the probe while keeping its seed. -/
@[expose] def reverse (G : Probe p) : Probe p := fun s x y => G s y x

omit [Fintype T] in
theorem Local.turn (g : Local (p := p) H F) :
    Local (p := p) (fun y x => H x y) (reverse (p := p) F) := by
  intro t
  rcases g t with ⟨u,x,y⟩|⟨u,x,y⟩
  · exact .inr ⟨u,x,fun _ _ => y _ _⟩
  exact .inl ⟨u,x,fun _ _ => y _ _⟩

theorem base_flip (F : Probe p) :
    baseProbe (p := p) (reverse (p := p) F) = baseProbe (p := p) F :=
  Avg.cong fun s => (Mean.swap _ _ (F s)).symm

theorem base_avg (F : I → Probe p) :
    baseProbe (p := p) (fun s x y => avg fun i => F i s x y) =
      avg fun i => baseProbe (p := p) (F i) := by
  unfold baseProbe independent
  simp only [Mean.pull]
  rw [Avg.interchange]

namespace Regular
variable (d : B.Regular)

theorem probe_avg (z : Word p.m) (F : I → Probe p) :
    d.probe z (fun s x y => avg fun i => F i s x y) = avg fun i => d.probe z (F i) := by
  unfold probe
  simp only [d.product,Mean.pull]
  refine Eq.trans ?_ (Avg.interchange _)
  exact Avg.cong fun _ => Avg.interchange _

theorem probe_sub (z : Word p.m) (F G : Probe p) :
    d.probe z (fun s x y => F s x y - G s x y) = d.probe z F - d.probe z G := by
  unfold probe
  simp only [subtract,Avg.sub]

theorem probe_add (z : Word p.m) (F G : Probe p) :
    d.probe z (fun s x y => F s x y + G s x y) = d.probe z F + d.probe z G := by
  unfold probe ideal
  simp only [Avg.add]

theorem probe_mono (z : Word p.m) {F G : Probe p} (h : ∀ s x y, F s x y ≤ G s x y) :
    d.probe z F ≤ d.probe z G :=
  Avg.mono fun _ => Avg.mono fun _ => Avg.mono fun _ => Avg.mono fun _ => h _ _ _

end Regular
end Machine

end PolylogExtractors.SplitState

end

/-! ## Transferring the hash test to either side of the encoder -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

variable {T : Type} [Fintype T] {c : ℕ} {H : p.State → p.State → T} {F : Probe p}

namespace Trap
open Bucket Budget
variable {z r : ℕ} (H : p.State → p.State → T) (P : T → p.State → Word m)
  (V : Word p.d → T → p.State → Finset (Word m))

variable {H} {d : B.Regular} {n : ℕ} {δ : ℝ}
  (D : Views d n δ) (L : Budget H c c) (b : ∀ s t y, (V s t y).card ≤ 2^r)
  (e : r+1+v ≤ z) (w : c+(z+1) ≤ n)

include D L b e w

theorem left (u : Word p.m) :
    d.probe u (test H P V z) ≤ 1/(2:ℝ)^v + δ := by
  have h (g : Key m z) := (abs_sub_le_iff.mp
    (D ((cost P L g).relax w w) (retained P V g) u)).1
  have i := Avg.le h
  rw [Avg.sub,← d.probe_avg,← base_avg] at i
  rw [add_comm]
  exact (sub_le_iff_le_add.mp i).trans (add_le_add le_rfl (tiny P V L b e))

theorem right (u : Word p.m) :
    d.probe u (reverse (p := p) (test H P V z)) ≤ 1/(2:ℝ)^v + δ := by
  have h (g : Key m z) := (abs_sub_le_iff.mp
    (D ((cost P L g).turn.relax w w) (retained P V g).turn u)).1
  have i := Avg.le h
  simp only [base_flip] at i
  rw [Avg.sub,← d.probe_avg,← base_avg] at i
  rw [add_comm]
  exact (sub_le_iff_le_add.mp i).trans (add_le_add le_rfl (tiny P V L b e))

end Trap
end Machine

end PolylogExtractors.SplitState

end

/-! ## The list recovered from the opposite state -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

variable {T : Type} [Fintype T] {c : ℕ} {H : p.State → p.State → T} {F : Probe p}

namespace Trap
open Bucket Budget Regular
variable (d : B.Regular) (H : p.State → p.State → T) (P : T → p.State → Word m)
    (k z : ℕ) (σ : p.Response → p.Response)

/-- Values with mass above `2⁻ᵏ` given first states compatible with `t`. Use uniform states when
the conditioning mass is nonpositive. -/
@[expose] def pool (μ : p.State → ℝ) (t : T) :=
  Net.heavy (inside μ (fibre H t)) k (P t)

/-- Indicator of initial mass at most `2⁻ᶻ` and conditional mass above `2⁻ᵏ` for the same value. -/
@[expose] def fee (μ : p.State → ℝ) (x y : p.State) : ℝ :=
  if x ∈ Heavy.rest (initial (p := p) H (H x y)) (P (H x y)) z ∧
    P (H x y) x ∈ pool H P k μ (H x y) then 1 else 0

/-- Union of heavy local values across all indices with responses prescribed by σ. -/
@[expose] def catalog (s : Word p.d) (t : T) (y : p.State) :=
  univ.biUnion fun i => pool H P k
    (d.side s (i,B.indexAt s y,σ (B.H i y.1))) t

omit [Fintype T] in
theorem list_size (s : Word p.d) (t : T) (y : p.State) :
    (catalog d H P k σ s t y).card ≤ 2^(p.r+k) := by
  unfold catalog
  refine card_biUnion_le.trans ?_
  refine (sum_le_sum (g := fun _ => 2^k) fun i _ =>
    Net.short (inside_source (d.source s _) _) k (P t)).trans_eq ?_
  rw [sum_const,card_univ,TV.card,pow_add,smul_eq_mul]

omit [Fintype T] in
theorem covered (s : Word p.d) (t : Point p) (x y : p.State)
    (e : B.indexAt s y = t.2.1) (u : σ (B.H t.1 y.1) = t.2.2) :
    fee H P k z (d.side s t) x y ≤ test H P (catalog d H P k σ) z s x y := by
  rw [fee]
  split
  · next r =>
    refine le_of_eq (power H P _ r.1 ?_).symm
    unfold catalog
    exact mem_biUnion.mpr ⟨t.1,mem_univ _,by rw [e,u]; exact r.2⟩
  exact nonneg _ _ _ _ _ _ _

end Trap
end Machine

end PolylogExtractors.SplitState

end

/-! # Errors confined to two unflagged local labels -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Trap
open Budget Regular
variable {T : Type} [Fintype T] {c z : ℕ} {H : p.State → p.State → T}
    {P Q : T → p.State → Word m} {A : T → p.State → p.State → ℝ} {δ : ℝ}

/-- The independent estimate after restricting to any two sets carrying light labels. -/
@[expose] def Diffuse (P Q : T → p.State → Word m) (A : T → p.State → p.State → ℝ)
    (k : ℕ) (δ : ℝ) :=
  ∀ t μ ν, Source μ 0 → Source ν 0 → ∀ s u, Replace.Light μ s (P t) k →
    Replace.Light ν u (Q t) k →
    mean μ ν (fun x y => if x ∈ s ∧ y ∈ u then A t x y else 0) ≤ δ

/-- States whose local value has probability at most 2^−z under the initial fiber law. -/
@[expose] def light (H : p.State → p.State → T) (P : T → p.State → Word m)
    (z : ℕ) (t : T) := Heavy.rest (initial (p := p) H t) (P t) z

/-- Retain the error contribution only when both local values are light. -/
@[expose] def error (H : p.State → p.State → T) (P Q : T → p.State → Word m)
    (A : T → p.State → p.State → ℝ) (z : ℕ) (x y : p.State) : ℝ :=
  if x ∈ light H P z (H x y) ∧ y ∈ light (fun j i => H i j) Q z (H x y)
  then A (H x y) x y else 0

theorem independent_bound (L : Budget H c c) (a : Diffuse (p := p) P Q A k δ)
    (e : k ≤ z) : independent p (error H P Q A z) ≤ δ := by
  have g := Mean.dice_source p.State
  apply L.each g g
  intro t
  let J := fun y x => H x y
  refine ⟨fun x y => if x ∈ light H P z t ∧ y ∈ light J Q z t then A t x y else 0,?_,?_⟩
  · intro x y l
    rw [error,l]
  refine a t _ _ (inside_source g _) (inside_source g _) _ _ ?_ ?_
  · exact fun x hx => (Heavy.light _ _ _ _ hx).trans (Vary.cheaper e)
  exact fun y hy => (Heavy.light _ _ _ _ hy).trans (Vary.cheaper e)

end Trap
end Machine

end PolylogExtractors.SplitState

end

/-! ## Two changed blocks of small mass almost always reject -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

variable {c : ℕ}

theorem marginal_again {X Y Z : Type} [Fintype X] [Fintype Y]
    (w : X → ℝ) (f : X → Y) (g : Y → Z) :
    marginalLaw (marginalLaw w f) g = marginalLaw w (g ∘ f) := by
  funext z
  have e := Compression.moved w f (fun y => if g y = z then (1:ℝ) else 0)
  simpa only [marginalLaw,Function.comp_apply,mul_ite,mul_one,mul_zero] using e.symm

namespace Primed
variable (z : B.Primed h v c)
include z

theorem rare_blocks {s t : Finset p.State} (a : Source μ 0) (b : Source ν 0)
    {f g : Change p} (x : Replace.Light μ s (block (p := p) ∘ f) (7*h))
    (y : Replace.Light ν t (block (p := p) ∘ g) (7*h)) :
    mean μ ν (fun i j => if i ∈ s ∧ j ∈ t then B.success (f i) (g j) else 0) ≤
      20*(1/(2:ℝ)^v) := by
  refine (Mean.congr _ _ ?_).le.trans
    ((Mean.on_set μ ν s t (fun i j => B.success (f i) (g j))).le.trans ?_)
  · intro i j
    congr 1
  have n : 1/(2:ℝ)^h ≤ 20*(1/(2:ℝ)^v) :=
    (Vary.cheaper (by have := z.level; omega : v ≤ h)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  refine Mean.restricted a b s t (fun _ _ => B.success_le _ _) n ?_
  intro u w
  rw [Mean.move₂ _ _ f g B.success]
  have ax := Boxes.is_source a.1 (Budget.positive u)
  have by' := Boxes.is_source b.1 (Budget.positive w)
  refine z.reject (History.source_zero (Net.marg_pos ax.1 _) ((Net.marg_sum _ _).trans ax.2.1))
    (History.source_zero (Net.marg_pos by'.1 _) ((Net.marg_sum _ _).trans by'.2.1)) ?_ ?_
  · rw [entropy,marginal_again]
    exact Folded.label_source a u x (by omega)
  rw [entropy,marginal_again]
  exact Folded.label_source b w y (by omega)

end Primed
end Machine

end PolylogExtractors.SplitState

end

/-! ## Removing the overweight labels separately on each component -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Trap
open Budget Regular
variable {T : Type} [Fintype T] {c z : ℕ} {H : p.State → p.State → T}
    {P Q : T → p.State → Word m} {A : T → p.State → p.State → ℝ} {δ : ℝ}

/-- First states whose values are light under both laws at their respective thresholds. -/
@[expose] def keep (H : p.State → p.State → T) (P : T → p.State → Word m)
    (k z : ℕ) (μ : p.State → ℝ) (t : T) :=
  (light H P z t).filter fun x => P t x ∉ pool H P k μ t

omit [Fintype T] in
theorem kept : ∀ t : T, Replace.Light (inside μ (fibre H t))
    (keep H P k z μ t) (P t) k := by
  intro t x hx
  exact le_of_not_gt fun e =>
    (mem_filter.mp hx).2 (mem_filter.mpr ⟨mem_univ _,e⟩)

private theorem scalar {a : ℝ} (e : a ≤ 1) (u v b c : Prop)
    [Decidable u] [Decidable v] [Decidable b] [Decidable c] :
    (if u ∧ v then a else 0) - ((if u ∧ b then 1 else 0) + (if v ∧ c then 1 else 0)) ≤
      if (u ∧ ¬ b) ∧ (v ∧ ¬ c) then a else 0 := by
  by_cases w : u ∧ v
  · obtain ⟨h,g⟩ := w
    by_cases i : b <;> by_cases j : c <;> simp [h,g,i,j] <;> linarith
  have t : ¬((u ∧ ¬ b) ∧ (v ∧ ¬ c)) := fun r => w ⟨r.1.1,r.2.1⟩
  rw [ite_eq_right w,ite_eq_right t]
  exact sub_le_self _ (by split_ifs <;> norm_num)

omit [Fintype T] in
theorem trim (e : ∀ t i j, A t i j ≤ 1) (H : p.State → p.State → T)
    (P Q : T → p.State → Word m) (k z : ℕ) (μ ν : p.State → ℝ) (x y : p.State) :
    error H P Q A z x y - (fee H P k z μ x y + fee (fun j i => H i j) Q k z ν y x) ≤
      if x ∈ keep H P k z μ (H x y) ∧ y ∈ keep (fun j i => H i j) Q k z ν (H x y)
        then A (H x y) x y else 0 := by
  unfold error keep light fee
  simp only [mem_filter]
  exact scalar (e (H x y) x y) _ _ _ _

theorem trimmed_bound (L : Budget H c c) (a : Diffuse (p := p) P Q A k δ)
    (e : ∀ t i j, A t i j ≤ 1) (z : ℕ) (u : Source μ 0) (w : Source ν 0) :
    mean μ ν (fun x y => error H P Q A z x y -
      (fee H P k z μ x y + fee (fun j i => H i j) Q k z ν y x)) ≤ δ := by
  refine (Mean.mono u w (trim e H P Q k z μ ν)).trans ?_
  apply L.each u w
  intro t
  let J := fun y x => H x y
  refine ⟨fun x y => if x ∈ keep H P k z μ t ∧ y ∈ keep J Q k z ν t then A t x y else 0,?_,?_⟩
  · intro x y l
    rw [l]
  exact a t _ _ (inside_source u _) (inside_source w _) _ _ (kept t) (kept t)

end Trap
end Machine

end PolylogExtractors.SplitState

end

/-! ## Bounding both local fees on one component of the ideal law -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Trap
open Budget Regular
variable {T : Type} [Fintype T] {c z : ℕ} {H : p.State → p.State → T}
    {P Q : T → p.State → Word m} {A : T → p.State → p.State → ℝ} {δ : ℝ}

variable (d : B.Regular)

/-- Average collision test against the heavy values gathered over all local indices. -/
@[expose] def flag (H : p.State → p.State → T) (P : T → p.State → Word m)
    (k z : ℕ) (σ : p.Response → p.Response) :=
  test H P (catalog d H P k σ) z

theorem component (L : Budget H c c) (a : Diffuse (p := p) P Q A k δ)
    (e : ∀ t i j, A t i j ≤ 1) (z : ℕ) (u : Word p.m) (s : Word p.d) (t : Point p) :
    (avg fun w => avg fun r =>
      let x := d.sample s t w
      let y := d.sample s (rightPoint B u t) r
      error H P Q A z x y -
        (flag d H P k z (B.graph u).symm s x y +
          flag d (fun j i => H i j) Q k z (B.graph u) s y x)) ≤ δ := by
  have g := trimmed_bound L a e z (d.source s t) (d.source s (rightPoint B u t))
  unfold side at g
  rw [Mean.sample] at g
  refine (Avg.mono fun w => Avg.mono fun r => ?_).trans g
  refine sub_le_sub_left (add_le_add ?_ ?_) _
  · apply covered d H P k z (B.graph u).symm
    · exact d.index _ _ _ _ _
    change (B.graph u).symm (B.H t.1 (d.draw s t.2.1 t.1 (B.mate u t.2.2) r).1) = t.2.2
    rw [d.answer]
    exact (B.graph u).symm_apply_apply _
  apply covered d (fun j i => H i j) Q k z (B.graph u)
  · exact d.index _ _ _ _ _
  exact congrArg (B.graph u) (d.answer s t.1 t.2.1 t.2.2 w)

end Trap
end Machine

end PolylogExtractors.SplitState

end

/-! ## Charging the two hash tests in the message law -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Trap
open Budget Regular
variable {T : Type} [Fintype T] {c z : ℕ} {H : p.State → p.State → T}
    {P Q : T → p.State → Word m} {A : T → p.State → p.State → ℝ} {δ : ℝ}

variable (d : B.Regular)

theorem ideal_bound {n : ℕ} {ε : ℝ} (D : Views d n ε)
    (L : Budget H c c) (a : Diffuse (p := p) P Q A k δ) (e : ∀ t i j, A t i j ≤ 1)
    (budget : c+(z+1) ≤ n) (save : p.r+k+1+v ≤ z) (u : Word p.m) :
    d.probe u (fun _ => error H P Q A z) ≤ δ + (1/(2:ℝ)^v + ε) + (1/(2:ℝ)^v + ε) := by
  let F := flag d H P k z (B.graph u).symm
  let G := reverse (p := p) (flag d (fun j i => H i j) Q k z (B.graph u))
  have g : d.probe u (fun s x y => error H P Q A z x y - (F s x y + G s x y)) ≤ δ :=
    Avg.le fun s => Avg.le fun t => component d L a e z u s t
  rw [d.probe_sub,d.probe_add] at g
  have a₁ : d.probe u F ≤ 1/(2:ℝ)^v + ε :=
    left P _ D L (list_size d H P k (B.graph u).symm) save budget u
  have a₂ : d.probe u G ≤ 1/(2:ℝ)^v + ε :=
    right Q _ D L.turn (list_size d (fun j i => H i j) Q k (B.graph u)) save budget u
  rw [add_assoc]
  exact (sub_le_iff_le_add.mp g).trans (add_le_add le_rfl (add_le_add a₁ a₂))

end Trap
end Machine

end PolylogExtractors.SplitState

end

/-! ## A uniform estimate for the two discarded cases -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Trap
open Budget Regular
variable {T : Type} [Fintype T] {c z : ℕ} {H : p.State → p.State → T}
    {P Q : T → p.State → Word m} {A : T → p.State → p.State → ℝ} {δ : ℝ}

/-- For every message the ideal and independent expectations sum to at most 50·2^−v. -/
@[expose] def modest (d : B.Regular) (v : ℕ) (f : p.State → p.State → ℝ) :=
  ∀ u, d.probe u (fun _ => f) + independent p f ≤ 50*(1/(2:ℝ)^v)

variable {n : ℕ} (g : B.Primed h v n)
include g

theorem losses (L : Budget H c c) (a : Diffuse (p := p) P Q A k δ)
    (e : ∀ t i j, A t i j ≤ 1) (b : δ ≤ 20*(1/(2:ℝ)^v))
    (budget : c+(z+1) ≤ n+20*h) (save : p.r+k+1+v ≤ z) :
    modest g.regular v (error H P Q A z) := by
  intro u
  have h₁ := ideal_bound g.regular g.ready L a e budget save u
  have h₂ := independent_bound L a (show k ≤ z by omega)
  linarith only [h₁,h₂,b,Vary.cheaper g.fine]

theorem small_answers (L : Budget H c c) (P Q : T → p.State → p.Response)
    (e : c ≤ n+13*h) :
    modest g.regular v (error H P Q (fun t x y => B.pass (P t x) (Q t y)) (2*h)) := by
  have := g.spare
  have := g.depth
  have := g.prec
  refine losses g L (k := h+3*p.a) (δ := 4*(1/(2:ℝ)^p.a)) ?_
    (fun _ _ _ => B.pass_le _ _) ?_ (by omega) (by omega)
  · intro t μ ν a b s u x y
    have o := g.check.rare a b x y le_rfl
    refine (Mean.congr _ _ ?_).le.trans o
    intro i j
    congr 1
  exact mul_le_mul (by norm_num) (Vary.cheaper g.fine) (by positivity) (by norm_num)

theorem small_blocks (L : Budget H c c) (f q : T → Change p) (e : c ≤ n+h) :
    modest g.regular v (error H (fun t => block (p := p) ∘ f t)
      (fun t => block (p := p) ∘ q t) (fun t x y => B.success (f t x) (q t y)) (9*h)) := by
  have := g.spare
  have := g.depth
  have := g.prec
  refine losses g L (k := 7*h) ?_ (fun _ _ _ => B.success_le _ _) le_rfl (by omega) (by omega)
  exact fun _ _ _ a b _ _ x y => g.rare_blocks a b x y

end Trap
end Machine

end PolylogExtractors.SplitState

end

/-! ## The local words needed to evaluate a key -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

/-- Shared 3e-bit word used to compute the two local key contributions. -/
abbrev Input (p : Format) := Word (p.e+(p.e+p.e))
/-- Shared input together with one e-bit contribution from each side. -/
abbrev Parts (p : Format) := Input p × Word p.e × Word p.e

/-- The first word is determined by the two blocks. The remaining evaluations are local. -/
structure Split (B : Machine p) where
  /-- Derive the shared key input from both q-bit state blocks. -/
  value : Word p.q → Word p.q → Input p
  /-- First state's local contribution given the shared input. -/
  left : Input p → p.State → Word p.e
  /-- Second state's local contribution given the same shared input. -/
  right : Input p → p.State → Word p.e
  /-- Assemble the short key from the shared input and both contributions. -/
  combine : Parts p → Word p.d
  equation : ∀ x y, let v := value (block (p := p) x) (block (p := p) y)
    combine (v, left v x, right v y) = B.key x y

end Machine

namespace Salt
open Tower
variable {j : ℕ} {p : Format}

/-- Apply the draw's affine map to the sum of contributions and retain d bits. -/
@[expose] def unpack (c : p.e = deg j) (Z : Machine.Parts p) :=
  let d := triple c Z.1
  window p.d 0 ((word c).symm
    (d.2.1 + nz d.2.2 * (word c Z.2.1 + word c Z.2.2)))

/-- Express the field key as a shared draw followed by two local evaluations. -/
@[expose] def decompose {A h v : ℕ} {a : JointCells.Kit A}
    (c : p.e = deg j) (G : Kit p) (b : Index.Valid a p h v) (Φ : Check p) :
    Machine.Split (build c G b Φ) where
  value := G
  left := fun w x => (word c).symm (lhs (line (p := p) c x) (nz (triple c w).1))
  right := fun w y => (word c).symm (rhs (line (p := p) c y) (nz (triple c w).1))
  combine := unpack (p := p) c
  equation := by
    intro x y
    change _ = shortKey (p := p) c G x y
    simp only [block,unpack,Equiv.apply_symm_apply,shortKey,whole,atDraw,from_parts]

end Salt

end PolylogExtractors.SplitState

end

/-! # Communication after at least one block has been sent -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Split
variable (w : B.Split) (u : Option (Word p.q) × Option (Word p.q))

/-- Evaluate `w` using the disclosed left block and actual right, or actual left and disclosed
right (default zero). -/
@[expose] def shared (x y : p.State) :=
  match u.1 with
  | some a => w.value a (block (p := p) y)
  | none => w.value (block (p := p) x) (u.2.getD 0)

/-- Exchange the shared input and the two local contributions needed to reconstruct the key. -/
@[expose] def exchange (x y : p.State) : Parts p :=
  let t := w.shared u x y
  (t, w.left t x, w.right t y)

theorem cost :
    Budget (w.exchange u) (4*p.e) (4*p.e) := by
  let k := p.e+(p.e+p.e)
  have e := TV.card k
  have a : Budget (w.shared u) k k := by
    rcases u with ⟨x,y⟩
    cases x with
    | none =>
      exact (Budget.left (Budget.labels (fun i => w.value
        (block (p := p) i) (y.getD 0)) e.le)).relax le_rfl (Nat.zero_le _)
    | some z =>
      exact (Budget.right (Budget.labels (fun i => w.value z
        (block (p := p) i)) e.le)).relax (Nat.zero_le _) le_rfl
  have h := a.thenRead (g := fun t x y => (w.left t x,w.right t y))
    (fun t => Budget.local_words (w.left t) (w.right t))
  rw [show k+p.e = 4*p.e by unfold k; omega] at h
  exact h

theorem exact_key {x y : p.State} (h : ¬(u.1 = none ∧ u.2 = none))
    (a : ∀ z, u.1 = some z → block (p := p) x = z)
    (b : ∀ z, u.2 = some z → block (p := p) y = z) :
    w.combine (w.exchange u x y) = B.key x y := by
  have eq : w.shared u x y = w.value (block (p := p) x) (block (p := p) y) := by
    rcases u with ⟨i,j⟩
    cases i with
    | none =>
      cases j with
      | none => exact False.elim (h ⟨rfl,rfl⟩)
      | some t => exact congrArg (w.value _) (b t rfl).symm
    | some t => exact congrArg (fun z => w.value z _) (a t rfl).symm
  simp only [exchange,eq,w.equation]

end Split
end Machine

end PolylogExtractors.SplitState

end

/-! ## Exchanging the two heavy labels at a given transcript -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Trap
open Budget Regular
variable {T : Type} [Fintype T] {c z : ℕ} {H : p.State → p.State → T}
    {P Q : T → p.State → Word m} {A : T → p.State → p.State → ℝ} {δ : ℝ}

/-- Optional heavy values disclosed by the two sides. -/
abbrev Flags (m : ℕ) := Option (Word m) × Option (Word m)

/-- Neither side has disclosed a heavy value. -/
@[expose] def empty (u : Flags m) := u.1 = none ∧ u.2 = none

/-- Reveal a local value if its conditional probability exceeds 2^−z. -/
@[expose] def speak (H : p.State → p.State → T)
    (P : T → p.State → Word m) (z : ℕ) (t : T) :=
  Heavy.label (initial (p := p) H t) (P t) z

/-- Append both sides' heavy values or absence markers to the transcript. -/
@[expose] def send (H : p.State → p.State → T)
    (P Q : T → p.State → Word m) (z : ℕ) (x y : p.State) :=
  (H x y, speak H P z (H x y) x, speak (fun j i => H i j) Q z (H x y) y)

omit [Fintype T] in
theorem send_budget (L : Budget H c c) (P Q : T → p.State → Word m) (z : ℕ) :
    Budget (send H P Q z) (c+(z+1)) (c+(z+1)) := by
  have h := Mean.dice_source p.State
  refine L.thenRead (g := fun t x y => (speak H P z t x,speak (fun j i => H i j) Q z t y)) ?_
  exact fun t => Heavy.exchange (inside_source h _) (inside_source h _) (P t) (Q t) _

omit [Fintype T] in
theorem error_eq (x y : p.State) :
    error H P Q A z x y = if empty (send H P Q z x y).2 then A (H x y) x y else 0 := by
  simp only [error,empty,send,light,Heavy.skip,speak]
  congr 1

end Trap
end Machine

end PolylogExtractors.SplitState

end

/-! ## The first round of local exchanges, including the unchanged flags -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Relay
open Trap
variable {T : Type} [Fintype T] {c n : ℕ}
  (w : B.Split) (H : p.State → p.State → T) (f g : T → Change p) (h : ℕ)

/-- Transcript and two bits indicating which local states remain unchanged. -/
abbrev Mark (T : Type) := T × Bool × Bool
/-- Marked transcript with any disclosed heavy q-bit blocks. -/
abbrev Row (T : Type) (p : Format) := Mark T × Flags p.q
/-- Row augmented by the shared key input and both local evaluations. -/
abbrev Seeded (T : Type) (p : Format) := Row T p × Parts p
/-- Key computation transcript with both indices for the changed states. -/
abbrev IndexPair (T : Type) (p : Format) := Seeded T p × Word p.r × Word p.r
/-- Transcript with any heavy crossed responses disclosed by their respective sides. -/
abbrev Final (T : Type) (p : Format) := IndexPair T p × Flags p.M

/-- Record the original transcript and whether each change fixes its state. -/
@[expose] def mark (x y : p.State) : Mark T :=
  (H x y,decide (f (H x y) x = x),decide (g (H x y) y = y))

/-- Extract the block after applying the local change selected by the transcript. -/
@[expose] def label (f : T → Change p) (t : Mark T) :=
  block (p := p) ∘ f t.1

/-- After marking fixed states, disclose transformed blocks whose conditional masses exceed
2^(−9h). -/
@[expose] def step (x y : p.State) : Row T p :=
  send (mark H f g) (label f) (label g) (9*h) x y

/-- Append the key computation on the transformed states using the disclosed blocks. -/
@[expose] def seeded (x y : p.State) : Seeded T p :=
  let r := step H f g h x y
  (r, w.exchange r.2 (f r.1.1 x) (g r.1.1 y))

/-- Both transformed indices under the key assembled from the exchanged data. -/
@[expose] def sent (t : Seeded T p) (x y : p.State) :=
  B.offer (some (w.combine t.2)) (f t.1.1.1 x) (g t.1.1.1 y)

/-- Append the two resulting indices to the key computation transcript. -/
@[expose] def recorded (x y : p.State) : IndexPair T p :=
  let t := seeded w H f g h x y
  (t, sent w f g t x y)

/-- Read the transformed left core using the reported right index. -/
@[expose] def left (B : Machine p) (f : T → Change p) (t : IndexPair T p) (x : p.State) :=
  B.H t.2.2 (f t.1.1.1.1 x).1

/-- Read the transformed right core using the reported left index. -/
@[expose] def right (B : Machine p) (g : T → Change p) (t : IndexPair T p) (y : p.State) :=
  B.H t.2.1 (g t.1.1.1.1 y).1

/-- Disclose crossed responses whose conditional probabilities exceed 2^(−2h). -/
@[expose] def final (x y : p.State) : Final T p :=
  send (recorded w H f g h) (left B f) (right B g) (2*h) x y

end Relay
end Machine

end PolylogExtractors.SplitState

end

/-! ## The transcript budget of an adaptive bit protocol -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Budget
variable {a b n : ℕ}

private theorem headTail {i j : ZMod 2} {u v : Word a} (h : prepend i u = prepend j v) :
    i = j ∧ u = v := by
  exact ⟨congrFun h 0,funext fun k => congrFun h k.succ⟩

private theorem addLeft :
    Function.Injective (fun z : ZMod 2 × Word a × Word b => (prepend z.1 z.2.1,z.2.2)) := by
  rintro ⟨x,u,v⟩ ⟨y,s,t⟩ h
  obtain ⟨d,e⟩ := Prod.mk.inj h
  obtain ⟨f,g⟩ := headTail d
  exact Prod.ext f (Prod.ext g e)

private theorem addRight :
    Function.Injective (fun z : ZMod 2 × Word a × Word b => (z.2.1,prepend z.1 z.2.2)) := by
  rintro ⟨x,u,v⟩ ⟨y,s,t⟩ h
  obtain ⟨d,e⟩ := Prod.mk.inj h
  obtain ⟨f,g⟩ := headTail e
  exact Prod.ext f (Prod.ext d g)

theorem protocol {L : WordPair n → Word a × Word b} (d : Protocol a b L) :
    Budget (fun x y => L (x,y)) a b := by
  induction d with
  | stop =>
    exact (left (Y := Word n) (singleton _)).relax (Nat.zero_le _) (Nat.zero_le _)
  | @left a b send next _ ih =>
    have c := labels send (show Fintype.card (ZMod 2) ≤ 2^1 by rw [ZMod.card,pow_one])
    have v := (left (Y := Word n) c).thenRead
      (g := fun t x y => next t (x,y)) ih
    rw [Nat.add_comm 1,Nat.zero_add] at v
    exact v.relabel addLeft
  | @right a b send next _ ih =>
    have c := labels send (show Fintype.card (ZMod 2) ≤ 2^1 by rw [ZMod.card,pow_one])
    have v := (right (X := Word n) c).thenRead
      (g := fun t x y => next t (x,y)) ih
    rw [Nat.add_comm 1,Nat.zero_add] at v
    exact v.relabel addRight

theorem pull {X Y T U V : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V]
    {H : X → Y → T} (L : Budget H a b) (f : U → X) (g : V → Y) :
    Budget (fun x y => H (f x) (g y)) a b := by
  refine ⟨fun x y u v h => L.cross _ _ _ _ h,fun y => ?_,fun x => ?_⟩
  · refine (card_le_card ?_).trans (L.first (g y))
    intro z e
    obtain ⟨x,rfl⟩ := named.mp e
    exact named.mpr ⟨f x,rfl⟩
  refine (card_le_card ?_).trans (L.last (f x))
  intro z e
  obtain ⟨y,rfl⟩ := named.mp e
  exact named.mpr ⟨g y,rfl⟩

end Budget

end PolylogExtractors.SplitState

end

/-! ## The combined charge for both rejection tests -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Relay
open Trap
variable {T : Type} [Fintype T] {c n : ℕ}
  (w : B.Split) (H : p.State → p.State → T) (f g : T → Change p) (h : ℕ)

variable {H h}

omit [Fintype T] in
theorem cost_mark (L : Budget H c c) :
    Budget (mark H f g) (c+1) (c+1) := by
  refine L.thenRead (g := fun t x y => (decide (f t x = x),decide (g t y = y))) ?_
  exact fun _ => Budget.exchange (Budget.labels _ (by simp)) (Budget.labels _ (by simp))

omit [Fintype T] in
theorem cost_seed {h : ℕ} (L : Budget H c c) :
    Budget (seeded w H f g h) (c+1+(9*h+1)+4*p.e) (c+1+(9*h+1)+4*p.e) := by
  have l : Budget (step H f g h) (c+1+(9*h+1)) (c+1+(9*h+1)) :=
    send_budget (cost_mark f g L) _ _ _
  exact l.thenRead (g := fun r x y => w.exchange r.2 (f r.1.1 x) (g r.1.1 y))
    (fun r => (w.cost r.2).pull (f r.1.1) (g r.1.1))

omit [Fintype T] in
theorem cost_record (z : B.Primed h v n) (L : Budget H c c) :
    Budget (recorded w H f g h) (c+10*h) (c+10*h) := by
  have a := (cost_seed w f g (h := h) L).thenRead (g := sent w f g)
    (fun t => Budget.local_words
      (fun x => B.indexAt (w.combine t.2) (f t.1.1.1 x))
      (fun y => B.indexAt (w.combine t.2) (g t.1.1.1 y)))
  have b : c+1+(9*h+1)+4*p.e+p.r ≤ c+10*h := by
    have := z.depth
    have := z.prec
    have := z.narrow
    have := z.spare
    omega
  exact a.relax b b

omit [Fintype T] in
theorem cost_final (z : B.Primed h v n) (L : Budget H c c) :
    Budget (final w H f g h) (c+13*h) (c+13*h) := by
  have e : c+10*h+(2*h+1) ≤ c+13*h := by have := z.level; omega
  exact (send_budget (cost_record w f g z L) _ _ (2*h)).relax e e

end Relay
end Machine

end PolylogExtractors.SplitState

end

/-! ## The transmitted words recover both exact indices on every continuing leaf -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Relay
open Trap
variable {T : Type} [Fintype T] {c n : ℕ}
  (w : B.Split) (H : p.State → p.State → T) (f g : T → Change p) (h : ℕ)

/-- Both local transformations leave their original states unchanged. -/
@[expose] def same (t : Mark T) := t.2.1 = true ∧ t.2.2 = true
/-- Neither transformed block was disclosed before computing the key. -/
@[expose] def blocked (t : IndexPair T p) := Trap.empty t.1.1.2
/-- Reject changes if both blocks are hidden or both responses are hidden. -/
@[expose] def force (t : Final T p) :=
  ¬same t.1.1.1.1 ∧ (blocked t.1 ∨ Trap.empty t.2)

/-- Actual decoder report under the two transcript-dependent transformations. -/
@[expose] def trueReport (B : Machine p) (H : p.State → p.State → T)
    (f g : T → Change p) (x y : p.State) := B.response (f (H x y)) (g (H x y)) x y

/-- Replace the actual report by rejection exactly when the final transcript requires it. -/
@[expose] def fast (x y : p.State) : Report p.m :=
  if force (final w H f g h x y) then some none else trueReport B H f g x y

omit [Fintype T] in
theorem exact_seed (x y : p.State) (e : ¬Trap.empty (step H f g h x y).2) :
    w.combine (seeded w H f g h x y).2 = B.key (f (H x y) x) (g (H x y) y) := by
  apply w.exact_key (step H f g h x y).2 e
  · exact fun _ v => Heavy.got (P := label f (mark H f g x y))
      (μ := initial (p := p) (mark H f g) (mark H f g x y)) (x := x) (r := 9*h) v
  exact fun _ v => Heavy.got (P := label g (mark H f g x y))
    (μ := initial (p := p) (fun j i => mark H f g i j) (mark H f g x y))
    (x := y) (r := 9*h) v

omit [Fintype T] in
theorem exact_output (x y : p.State) (e : ¬blocked (recorded w H f g h x y)) :
    B.test (left B f (recorded w H f g h x y) x) (right B g (recorded w H f g h x y) y) =
      B.decode (f (H x y) x) (g (H x y) y) := by
  let X := f (H x y) x
  let Y := g (H x y) y
  change B.decodeAt (w.combine (seeded w H f g h x y).2) X Y = B.decode X Y
  rw [exact_seed w H f g h x y e]
  rfl

end Relay
end Machine

end PolylogExtractors.SplitState

end

/-! ## Local values held by one side as specified by the transcript -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
/-- The holder can vary across leaves, with the choice public from that leaf. -/
@[expose] def Held {X Y T U : Type} (H : X → Y → T) (F : X → Y → U) :=
  ∀ t, (∃ u : X → U, ∀ x y, H x y = t → F x y = u x) ∨
        ∃ u : Y → U, ∀ x y, H x y = t → F x y = u y

namespace Held
variable {X Y T U Z : Type} {H : X → Y → T} {F : X → Y → U}

theorem post (a : Held H F) (G : T → U → Z) :
    Held H (fun x y => G (H x y) (F x y)) := by
  intro t
  rcases a t with ⟨f,h⟩|⟨f,h⟩
  · exact Or.inl ⟨fun x => G t (f x),fun x y e => congrArg₂ G e (h x y e)⟩
  exact Or.inr ⟨fun y => G t (f y),fun x y e => congrArg₂ G e (h x y e)⟩

theorem tested (a : Held H F) (G : T → U → ℝ) (h : ∀ t, unitTest (G t)) :
    LeafTest H (fun x y => G (H x y) (F x y)) := by
  intro t
  rcases a t with ⟨f,g⟩|⟨f,g⟩
  · exact Or.inl ⟨fun x => G t (f x),fun _ => h _ _,fun x y e => congrArg₂ G e (g x y e)⟩
  exact Or.inr ⟨fun y => G t (f y),fun _ => h _ _,fun x y e => congrArg₂ G e (g x y e)⟩

end Held

namespace Machine.Trap
variable {p : Format} {T U : Type} {m : ℕ}

theorem one_holder (H : p.State → p.State → T) (P Q : T → p.State → Word m)
    (k : ℕ) (W : T → Word m → Word m → U) (u : T → U) :
    Held (send H P Q k) (fun x y =>
      if empty (send H P Q k x y).2 then u (H x y) else W (H x y) (P (H x y) x) (Q (H x y) y)) := by
  rintro ⟨t,a,b⟩
  cases a with
  | some z =>
    right
    refine ⟨fun y => W t z (Q t y),?_⟩
    intro x y e
    obtain ⟨l,r⟩ := Prod.mk.inj e
    have h : P (H x y) x = z := Heavy.got (Prod.mk.inj r).1
    subst t
    simp [e,empty,h]
  | none =>
    left
    cases b with
    | none =>
      refine ⟨fun _ => u t,?_⟩
      intro x y e
      have g : H x y = t := (Prod.mk.inj e).1
      simp [e,empty,g]
    | some z =>
      refine ⟨fun x => W t (P t x) z,?_⟩
      intro x y e
      obtain ⟨l,r⟩ := Prod.mk.inj e
      have h : Q (H x y) y = z := Heavy.got (Prod.mk.inj r).2
      subst t
      simp [e,empty,h]

end Machine.Trap

end PolylogExtractors.SplitState

end
