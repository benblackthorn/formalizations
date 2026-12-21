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

@[expose] def initial (t : T) := inside (dice p.State) (fibre H t)

@[expose] def inspect (g : Key m z) : Probe p := fun s x y =>
  hit (initial (p := p) H (H x y)) (P (H x y)) g (V s (H x y) y) x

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

@[expose] def pool (μ : p.State → ℝ) (t : T) :=
  Net.heavy (inside μ (fibre H t)) k (P t)

@[expose] def fee (μ : p.State → ℝ) (x y : p.State) : ℝ :=
  if x ∈ Heavy.rest (initial (p := p) H (H x y)) (P (H x y)) z ∧
    P (H x y) x ∈ pool H P k μ (H x y) then 1 else 0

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
