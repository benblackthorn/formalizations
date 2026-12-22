module

public import PECodecDeficitBound

public section
noncomputable section

/-! # Uniform words on both projections of one state -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

theorem uniform_core (p : Format) : rich (p := p) (dice p.State) (p.x+p.q) := by
  change Source (law (fun x : p.Core × Word p.e => Fin.appendEquiv p.x p.q x.1)) _
  rw [Mean.ignore (Y := Word p.e) (Fin.appendEquiv p.x p.q)]
  let E : p.Core ≃ Word (p.x+p.q) := Fin.appendEquiv p.x p.q
  have a := Mean.law_source E
  refine ⟨a.1,a.2.1,fun x => ?_⟩
  change law E x ≤ _
  rw [Mean.law_mass]
  refine le_of_eq ((Avg.cong ?_).trans ((Avg.reindex E
    (fun y => if y = x then (1:ℝ) else 0)).trans ?_))
  · intro t
    congr 1
  simp only [avg,sum_ite_eq',mem_univ,↓reduceIte,TV.card_real]

theorem uniform_block (p : Format) : entropy (p := p) (dice p.State) p.q := by
  unfold entropy
  change Source (law (fun x : p.Core × Word p.e => x.1.2)) _
  rw [Mean.ignore (Y := Word p.e) (fun x : p.Core => x.2)]
  have a := Mean.law_source (fun x : p.Core => x.2)
  refine ⟨a.1,a.2.1,fun x => ?_⟩
  rw [Mean.law_mass,Avg.product]
  refine Avg.le fun _ => ?_
  refine (Avg.cong (g := fun y => if y = x then (1:ℝ) else 0) ?_).le.trans ?_
  · intro t
    congr 1
  simp only [avg,sum_ite_eq',mem_univ,↓reduceIte,TV.card_real,le_refl]

theorem density_nonneg (B : Machine p) (z : Word p.m) (s : Word p.d) (x y : p.State) :
    0 ≤ B.density z s x y := by unfold density; split <;> positivity

end Machine

end PolylogExtractors.SplitState

end

/-! ## Either retained state, with the numerical seed visible -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

variable {T : Type} [Fintype T] {c : ℕ} {H : p.State → p.State → T}
/-- A real-valued test of a seed and two local states. -/
abbrev Probe (p : Format) := Word p.d → p.State → p.State → ℝ

/-- On each transcript fiber one side and the seed determine the test in `[0,1]`. -/
@[expose] def Local (H : p.State → p.State → T) (F : Probe p) :=
  ∀ t, (∃ u : Word p.d → p.State → ℝ, (∀ s, unitTest (u s)) ∧
          ∀ x y, H x y = t → ∀ s, F s x y = u s x) ∨
        ∃ u : Word p.d → p.State → ℝ, (∀ s, unitTest (u s)) ∧
          ∀ x y, H x y = t → ∀ s, F s x y = u s y

/-- Average the probe over seeds with weight one minus the fixed-seed decoding density. -/
@[expose] def abridged (B : Machine p) (z : Word p.m) (F : Probe p) (x y : p.State) :=
  avg fun s => (1-B.density z s x y) * F s x y

omit [Fintype T] in
theorem Local.unit {F : Probe p} (d : Local (p := p) H F)
    (s : Word p.d) (x y : p.State) : 0 ≤ F s x y ∧ F s x y ≤ 1 := by
  rcases d (H x y) with ⟨u,a,b⟩|⟨u,a,b⟩
  · rw [b x y rfl]
    exact a _ _
  rw [b x y rfl]
  exact a _ _

/-- Permutation matching each left response to the unique right response decoding to z. -/
@[expose] def graph (B : Machine p) (z : Word p.m) : p.Response ≃ p.Response :=
  Equiv.ofBijective _ (B.permutes z)

theorem standard (B : Machine p) (z : Word p.m) (s : Word p.d) (x y : p.State) :
    1-B.density z s x y =
      Deficit.diff (B.graph z (B.answerAt s x y)) (B.answerAt s y x) := by
  simp only [density,decodeAt,mate_iff,Deficit.diff,graph,Equiv.ofBijective_apply]
  congr 2

theorem inverted (B : Machine p) (z : Word p.m) (s : Word p.d) (x y : p.State) :
    1-B.density z s x y =
      Deficit.diff ((B.graph z).symm (B.answerAt s y x)) (B.answerAt s x y) := by
  rw [B.standard]
  unfold Deficit.diff
  simp only [Equiv.eq_symm_apply,eq_comm]

end Machine

end PolylogExtractors.SplitState

end

/-! ## Forgetting the message on a transcript independent of the numerical seed -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

variable {T : Type} [Fintype T] {c : ℕ} {H : p.State → p.State → T} {F : Probe p}

/-- Expectation under two independent uniformly sampled states. -/
abbrev independent (p : Format) := mean (dice p.State) (dice p.State)

theorem split_abridged (B : Machine p) (z : Word p.m) (μ ν : p.State → ℝ) (F : Probe p) :
    mean μ ν (B.abridged z F) =
      avg fun s => mean μ ν (fun x y => (1 - B.density z s x y) * F s x y) :=
  Mean.pull _ _ _

theorem Clean.forget (g : B.Clean h v)
    (cost : p.M+2*h+(c+p.a) ≤ p.x+p.q) (fund : 3*h+(c+p.a) ≤ p.q)
    (L : Budget H c c) (d : Local (p := p) H F) (z : Word p.m) :
    independent p (B.abridged z F) ≤ 2 * (1/(2:ℝ)^v) + 2 * (1/(2:ℝ)^p.a) := by
  have a := Mean.dice_source p.State
  refine L.bound a a p.a (by positivity) (fun x y => Avg.le fun s => ?_) ?_
  · exact (mul_le_of_le_one_left (d.unit s x y).1
      (sub_le_self _ (B.density_nonneg z s x y))).trans (d.unit s x y).2
  intro t e₁ e₂
  have a₁ := Boxes.is_source a.1 (Budget.positive e₁)
  have a₂ := Boxes.is_source a.1 (Budget.positive e₂)
  have x := g.answer a₁ a₂ (Budget.loss a (uniform_core p) e₁ cost)
    (Budget.loss a (uniform_block p) e₂ fund)
  have y := g.answer a₂ a₁ (Budget.loss a (uniform_core p) e₂ cost)
    (Budget.loss a (uniform_block p) e₁ fund)
  rcases d t with ⟨u,hu,e⟩|⟨u,hu,e⟩
  · refine (L.on_leaf (g := B.abridged z (fun s i _ => u s i)) _ _ t ?_).le.trans ?_
    · exact fun i j eq => Avg.cong fun s => congrArg (_ * ·) (e i j eq s)
    rw [Mean.swap]
    simp only [abridged,inverted]
    rw [Mean.pull]
    exact Separation.retained B _ (B.graph z).symm a₂ a₁ y x hu
  refine (L.on_leaf (g := B.abridged z (fun s _ j => u s j)) _ _ t ?_).le.trans ?_
  · exact fun i j eq => Avg.cong fun s => congrArg (_ * ·) (e i j eq s)
  rw [split_abridged]
  simp only [standard]
  exact Separation.retained B _ (B.graph z) a₁ a₂ x y hu

end Machine

end PolylogExtractors.SplitState

end

/-! ## Both directions of the comparison on a retained state -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

variable {T : Type} [Fintype T] {c : ℕ} {H : p.State → p.State → T} {F : Probe p}

/-- Expected probe on two independent uniform states and a fresh uniform key. -/
@[expose] def baseProbe (F : Probe p) := avg fun s => independent p (F s)
/-- Average over uniform seeds and state pairs conditioned to decode z at each seed. -/
@[expose] def Regular.probe (d : B.Regular) (z : Word p.m) (F : Probe p) :=
  avg fun s => d.ideal z s (F s)

omit [Fintype T] in
theorem Local.complement (d : Local (p := p) H F) :
    Local (p := p) H (fun s i j => 1-F s i j) := by
  have g (u : Word p.d → p.State → ℝ) (h : ∀ s, unitTest (u s)) :
      ∀ s, unitTest (fun x => 1-u s x) := by
    intro s x
    exact ⟨sub_nonneg.mpr (h _ _).2,sub_le_self _ (h _ _).1⟩
  intro t
  rcases d t with ⟨u,hu,e⟩|⟨u,hu,e⟩
  · exact Or.inl ⟨_,g _ hu,fun x y b s => congrArg (1-·) (e x y b s)⟩
  exact Or.inr ⟨_,g _ hu,fun x y b s => congrArg (1-·) (e x y b s)⟩

theorem Regular.bridge (d : B.Regular) (z : Word p.m) (F : Probe p) :
    independent p (B.abridged z F) = baseProbe (p := p) F - d.probe z F := by
  rw [independent,split_abridged,baseProbe,Regular.probe,← Avg.sub]
  exact Avg.cong fun s => by simp only [sub_mul,one_mul,Mean.sub,d.conditional]

theorem Regular.flip (d : B.Regular) (z : Word p.m) (F : Probe p) :
    independent p (B.abridged z (fun s x y => 1-F s x y)) =
      d.probe z F - baseProbe (p := p) F := by
  rw [d.bridge]
  unfold baseProbe Regular.probe independent
  rw [← Avg.sub,← Avg.sub]
  refine Avg.cong fun s => ?_
  have a := Mean.dice_source p.State
  rw [Mean.sub,Mean.const a a,d.subtract,d.ideal_scalar]
  ring

/-- Local probes with m-bit budgets distinguish ideal and independent samples by at most δ. -/
@[expose] def Views (d : B.Regular) (m : ℕ) (δ : ℝ) :=
  ∀ {T : Type} [Fintype T] {H : p.State → p.State → T} {F : Probe p},
    Budget H m m → Local (p := p) H F → ∀ z,
      |d.probe z F - baseProbe (p := p) F| ≤ δ

theorem Clean.views (g : B.Clean h v) (d : B.Regular)
    (cost : p.M+2*h+(c+p.a) ≤ p.x+p.q) (fund : 3*h+(c+p.a) ≤ p.q) :
    Views d c (2 * (1/(2:ℝ)^v) + 2 * (1/(2:ℝ)^p.a)) := by
  intro T _ H F L W z
  have h₁ := g.forget cost fund L W z
  have h₂ := g.forget cost fund L W.complement z
  rw [d.bridge] at h₁
  rw [d.flip] at h₂
  exact abs_sub_le_iff.mpr ⟨h₂,h₁⟩

end Machine

end PolylogExtractors.SplitState

end

/-! ## Using the conditional law on all leaves of a transcript -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Budget
open Boxes
variable {X Y T : Type} [Fintype X] [Fintype Y] [Fintype T] [Nonempty X] [Nonempty Y]
  {a b : ℕ} {H : X → Y → T} {μ : X → ℝ} {ν : Y → ℝ}

/-- Condition on S when its mass is positive, otherwise use the uniform law. -/
@[expose] def inside (μ : X → ℝ) (S : Finset X) :=
  if 0 < wt μ S then Boxes.cond μ S else dice X

omit [Fintype Y] [Nonempty Y] [Fintype T] in
theorem inside_source (u : Source μ 0) (S : Finset X) : Source (inside μ S) 0 := by
  unfold inside
  split
  next e => exact is_source u.1 e
  exact Mean.dice_source _

omit [Nonempty X] [Nonempty Y] in
theorem each {f : X → Y → ℝ} {δ : ℝ} (L : Budget H a b) (u : Source μ 0) (v : Source ν 0)
    (h : ∀ t, ∃ g : X → Y → ℝ, (∀ x y, H x y = t → f x y = g x y) ∧
       mean (inside μ (row H t).1) (inside ν (row H t).2) g ≤ δ) :
    mean μ ν f ≤ δ := by
  rw [L.disintegrate u v]
  calc
    _ ≤ ∑ t, wt μ (row H t).1 * wt ν (row H t).2 * δ := by
      refine sum_le_sum fun t _ => ?_
      obtain ⟨g,e,r⟩ := h t
      have l := nn u.1 (row H t).1
      have z := nn v.1 (row H t).2
      rcases l.eq_or_lt with w|w
      · rw [← w,zero_mul,zero_mul,zero_mul]
      rcases z.eq_or_lt with j|j
      · rw [← j,mul_zero,zero_mul,zero_mul]
      rw [inside,inside,ite_eq_left w,ite_eq_left j] at r
      rw [L.on_leaf μ ν t e]
      exact mul_le_mul_of_nonneg_left r (mul_nonneg l z)
    _ = δ := by rw [← sum_mul,L.total u v,one_mul]

end Budget

end PolylogExtractors.SplitState

end

/-! ## A block determines an entropy lower bound for the full core -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

theorem core_source (a : Source μ 0) (x : entropy (p := p) μ k) (e : l ≤ k) :
    rich (p := p) μ l := by
  let E : p.Core ≃ Word (p.x+p.q) := Fin.appendEquiv p.x p.q
  refine ⟨Net.marg_pos a.1 _,(Net.marg_sum _ _).trans a.2.1,fun z => ?_⟩
  refine le_trans ?_ ((x.2.2 (E.symm z).2).trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) e)))
  refine sum_le_sum fun t _ => ?_
  by_cases b : coreBits (p := p) t = z
  · have g : block (p := p) t = (E.symm z).2 := congrArg Prod.snd
      ((E.symm_apply_apply t.1).symm.trans (congrArg E.symm b))
    simp only [ite_eq_left b,ite_eq_left g,le_refl]
  rw [ite_eq_right b]
  split <;> first | exact a.1 _ | exact le_rfl

theorem Clean.light_prefix (g : B.Clean h v) (a : Source μ 0) (b : Source ν 0)
    (x : entropy (p := p) μ (6*h)) (y : entropy (p := p) ν (6*h)) :
    B.crossed μ ν (window (3*h) 0) v :=
  g.first a b (core_source a x (by omega)) (Compression.source_mono y (by omega))

end Machine

end PolylogExtractors.SplitState

end

/-! ## Marking likely answer prefixes at a pair of public indices -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Reject
open Budget
variable (B : Machine p)

/-- Both index values computed at the same prescribed key. -/
@[expose] def record (s : Word p.d) (x y : p.State) := (B.indexAt s x,B.indexAt s y)

theorem seen (s : Word p.d) : Budget (record B s) p.r p.r :=
  Budget.local_words _ _

/-- Condition the first state on compatibility with indices i,j, defaulting to uniform. -/
@[expose] def localLaw (μ : p.State → ℝ) (s : Word p.d) (i j : Word p.r) :=
  inside μ (fibre (record B s) (i,j))

theorem reversed (ν : p.State → ℝ) (s : Word p.d) (i j : Word p.r) :
    inside ν (row (record B s) (i,j)).2 = localLaw B ν s j i := by
  unfold localLaw
  congr 1
  ext y
  simp only [row,fibre,mem_filter,mem_univ,true_and,record,Prod.mk.injEq]
  simp only [and_comm]

/-- First `3h` bits of responses with mass above `2^(−2h)` under `localLaw` at indices `i,j`,
padded with zeros as needed. -/
@[expose] def palette (μ : p.State → ℝ) (h : ℕ) (s : Word p.d) (i j : Word p.r) :=
  (Net.heavy (localLaw B μ s i j) (2*h) (Separation.read B j)).image (window (3*h) 0)

/-- Indicator that the proposed prefix matches a conditionally heavy response. -/
@[expose] def marked (μ : p.State → ℝ) (h : ℕ) : Lens p (3*h) :=
  fun s i j P => if P ∈ palette B μ h s i j then 1 else 0

theorem bounded (μ : p.State → ℝ) (h : ℕ) (s : Word p.d) (i j : Word p.r) :
    unitTest (marked B μ h s i j) := by
  intro P
  rw [marked]
  split <;> norm_num

theorem count (a : Source μ 0) (h : ℕ) (s : Word p.d) (i j : Word p.r) :
    avg (marked B μ h s i j) ≤ 1/(2:ℝ)^h := by
  have u : (palette B μ h s i j).card ≤ 2^(2*h) := card_image_le.trans
    (Net.short (inside_source a _) _ _)
  unfold marked
  rw [avg,TV.card_real]
  simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
  refine (div_le_div_of_nonneg_right (show ((palette B μ h s i j).card:ℝ) ≤ (2:ℝ)^(2*h)
    by exact_mod_cast u) (by positivity)).trans (le_of_eq ?_)
  rw [show 3*h = 2*h+h by omega,pow_add]
  field_simp

end Reject
end Machine

end PolylogExtractors.SplitState

end

/-! # Numerical and actual seeds for one marked answer -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Reject
open Budget
variable (B : Machine p)

/-- Test whether the actual crossed response shares its prefix with a heavy response. -/
@[expose] def alarm (μ : p.State → ℝ) (h : ℕ) (s : Word p.d) (x y : p.State) :=
  marked B μ h s (B.indexAt s x) (B.indexAt s y) (window (3*h) 0 (B.answerAt s x y))

theorem clean (g : B.Clean h v)
    (a : Source μ 0) (b : Source ν 0)
    (x : entropy (p := p) μ (6*h)) (y : entropy (p := p) ν (6*h)) :
    (avg fun s => mean μ ν (alarm B μ h s)) ≤ 1/(2:ℝ)^v + 1/(2:ℝ)^h := by
  have d := g.light_prefix a b x y _ (bounded B μ h)
  simp only [Mean.sub,Avg.sub] at d
  exact (sub_le_iff_le_add.mp d).trans (add_le_add le_rfl
    (Avg.le fun _ => Mean.le a b fun _ _ => count B a h _ _ _))

variable {B}

theorem shift {K : SeedMap p} (w : KeyLaw (p := p) K h)
    (a : Source μ 0) (b : Source ν 0)
    (x : entropy (p := p) μ (6*h)) (y : entropy (p := p) ν (6*h))
    (e : p.r+p.a ≤ 3*h) (s : Word p.d) :
    mean μ ν (fun i j => if K i j = s then alarm B μ h s i j else 0) -
      (1/(2:ℝ)^p.d) * mean μ ν (alarm B μ h s) ≤ 6*(1/(2:ℝ)^p.a) := by
  have w' : Budget (fun (_ : p.State) y => B.indexAt s y) p.r p.r :=
    (Budget.right (Budget.labels (B.indexAt s) (TV.card _).le)).relax (Nat.zero_le _) le_rfl
  have l : LeafTest (fun (_ : p.State) y => B.indexAt s y) (alarm B μ h s) := by
    intro j
    left
    refine ⟨fun i => marked B μ h s (B.indexAt s i) j (window (3*h) 0 (B.H j i.1)),
      fun _ => bounded _ _ _ _ _ _ _,?_⟩
    intro i y eq
    subst j
    rfl
  have t := w.leaf a b x y id id s none (alarm B μ h s) (fun _ _ => bounded B μ h s _ _ _) w'
    (by omega) l
  simpa only [strike,keyReport,id_eq,and_self,↓reduceIte,Mean.sub,Mean.smul] using t

end Reject
end Machine

end PolylogExtractors.SplitState

end

/-! ## When neither answer is common the independent check pays -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Reject
open Budget
variable (B : Machine p)

/-- Acceptance indicator at prescribed indices restricted to pairs of conditionally light
responses. -/
@[expose] def unseen (μ ν : p.State → ℝ) (h : ℕ) (s : Word p.d) (i j : Word p.r)
    (x y : p.State) :=
  if x ∈ Heavy.rest (localLaw B μ s i j) (Separation.read B j) (2*h) ∧
      y ∈ Heavy.rest (localLaw B ν s j i) (Separation.read B i) (2*h) then
    B.pass (Separation.read B j x) (Separation.read B i y)
  else 0

/-- Contribution from accepted light responses at the actual pair of seeded indices. -/
@[expose] def residue (μ ν : p.State → ℝ) (h : ℕ) (s : Word p.d) (x y : p.State) :=
  unseen B μ ν h s (B.indexAt s x) (B.indexAt s y) x y

theorem double (a : Source μ 0) (b : Source ν 0) (u : B.CheckLaw h) (e : 3*p.a ≤ h)
    (s : Word p.d) : mean μ ν (residue B μ ν h s) ≤ 4*(1/(2:ℝ)^p.a) := by
  apply (seen B s).each a b
  rintro ⟨i,j⟩
  refine ⟨unseen B μ ν h s i j,?_,?_⟩
  · intro x y w
    obtain ⟨r,t⟩ := Prod.mk.inj w
    subst i j
    rfl
  rw [reversed]
  have w := u.rare (inside_source a (fibre (record B s) (i,j)))
    (inside_source b (fibre (record B s) (j,i)))
    (Heavy.light _ (Separation.read B j) (2*h)) (Heavy.light _ (Separation.read B i) (2*h))
    (by omega)
  refine (Mean.congr _ _ ?_).le.trans w
  intro x y
  unfold unseen localLaw
  congr 1

theorem triggered (μ : p.State → ℝ) (h : ℕ) (s : Word p.d) (x y : p.State)
    (r : x ∉ Heavy.rest (localLaw B μ s (B.indexAt s x) (B.indexAt s y))
      (Separation.read B (B.indexAt s y)) (2*h)) :
    alarm B μ h s x y = 1 := by
  rw [alarm,marked]
  apply ite_eq_left
  refine mem_image.mpr ⟨Separation.read B (B.indexAt s y) x,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
  by_contra e
  apply r
  rw [Heavy.skip,Heavy.label,ite_eq_right e]

theorem pay (μ ν : p.State → ℝ) (h : ℕ) (s : Word p.d) (x y : p.State) :
    B.pass (B.answerAt s x y) (B.answerAt s y x) ≤
      alarm B μ h s x y + alarm B ν h s y x + residue B μ ν h s x y := by
  have a : 0 ≤ alarm B μ h s x y := (bounded B μ h s _ _ _).1
  have b : 0 ≤ alarm B ν h s y x := (bounded B ν h s _ _ _).1
  rw [residue,unseen]
  split
  · exact le_add_of_nonneg_left (add_nonneg a b)
  next e =>
    rw [add_zero]
    refine (B.pass_le _ _).trans ?_
    rcases not_and_or.mp e with e|e
    · rw [triggered B μ h s x y e]
      exact le_add_of_nonneg_right b
    rw [triggered B ν h s y x e]
    exact le_add_of_nonneg_left a

end Reject
end Machine

end PolylogExtractors.SplitState

end

/-! ## Summing over numerical values of the actual key -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Reject
open Budget
variable (B : Machine p)

theorem actual (μ ν : p.State → ℝ) (K : SeedMap p) (F : Probe p) :
    mean μ ν (fun i j => F (K i j) i j) =
      ∑ s, mean μ ν (fun i j => if K i j = s then F s i j else 0) := by
  rw [← Mean.fin _ _ (fun s i j => if K i j = s then F s i j else 0)]
  refine Mean.congr _ _ fun i j => ?_
  simp

theorem alarm_sum (g : B.Clean h v) {K : SeedMap p} (w : KeyLaw (p := p) K h)
    (a : Source μ 0) (b : Source ν 0)
    (x : entropy (p := p) μ (6*h)) (y : entropy (p := p) ν (6*h)) (e : p.r+p.a ≤ 3*h) :
    mean μ ν (fun i j => alarm B μ h (K i j) i j) ≤
      (2:ℝ)^p.d * (6*(1/2^p.a)) + (1/2^v+1/2^h) := by
  rw [actual μ ν K (alarm B μ h)]
  refine (sum_le_sum fun s _ => sub_le_iff_le_add.mp (shift (B := B) w a b x y e s)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,TV.card_real]
  refine add_le_add le_rfl ?_
  have t := clean B g a b x y
  rw [← Bit.fair_avg] at t
  exact t

theorem residue_sum (a : Source μ 0) (b : Source ν 0) (u : B.CheckLaw h) (e : 3*p.a ≤ h) :
    mean μ ν (fun i j => residue B μ ν h (B.key i j) i j) ≤
      (2:ℝ)^p.d * (4*(1/2^p.a)) := by
  rw [actual μ ν B.key (residue B μ ν h)]
  have step (s : Word p.d) : mean μ ν
      (fun i j => if B.key i j = s then residue B μ ν h s i j else 0) ≤ 4*(1/(2:ℝ)^p.a) := by
    refine (Mean.mono a b ?_).trans (double B a b u e s)
    intro i j
    split
    · exact le_rfl
    rw [residue,unseen]
    split <;> first | exact B.pass_nonneg _ _ | exact le_rfl
  refine (sum_le_sum (s := univ) fun s _ => step s).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,card_univ,TV.card_real]

end Reject
end Machine

end PolylogExtractors.SplitState

end

/-! ## Charging the pair seed to the original entropy gap -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Charge
open JointCells

variable {A n g V W : ℕ}

theorem reduce (hg : 200 ≤ g) (hb : (3200+200*400^A)*V ≤ W)
    (h : sufficient A n g 0 W) : sufficient A (n+n) (g/100) 0 V := by
  have h₁ : g ≤ 200*(g/100) := by omega
  refine ⟨by omega,?_⟩
  rcases h.2 with e|e
  · left
    have hx : 0+scale (n+n)^2 ≤ 4*(0+scale n^2) := by
      have hs := Nat.pow_le_pow_left (Bill.stretch (n := n) (n' := n+n) le_rfl) 2
      rw [mul_pow] at hs
      omega
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 100),mul_comm _ 100]
    calc
      _ ≤ 100*(V*(4*(0+scale n^2))^2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _))
      _ = 1600*V*(0+scale n^2)^2 := by ring
      _ ≤ W*(0+scale n^2)^2 := Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_right V (by omega : 1600 ≤ 3200+200*400^A)).trans hb)
      _ ≤ g := e
  · right
    refine Nat.le_of_mul_le_mul_left (c := 200*200^A) ?_ (by positivity)
    calc
      _ = 200*400^A*V*(0+1)^2*n^A := by
        rw [show 400=200*2 by decide,mul_pow,← two_mul n,mul_pow]
        ring
      _ ≤ W*(0+1)^2*n^A := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        ((Nat.mul_le_mul_right V (Nat.le_add_left _ 3200)).trans hb))
      _ ≤ g*g^A := e
      _ ≤ 200*(g/100)*(200*(g/100))^A := Nat.mul_le_mul h₁ (Nat.pow_le_pow_left h₁ A)
      _ = 200*200^A*(g/100*(g/100)^A) := by rw [mul_pow]; ring

end Charge

end PolylogExtractors.SplitState

end

/-! ## Lengths of the code and the common threshold constant -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Spec
open JointCells Tower
variable {A : ℕ} (kit : Kit A) (p : Params)

/-- Common cost for the joint seed, index hash and two response hashes. -/
@[expose] def cost := 2^180 + ((3200*kit.C)^2*2 + (3200+200*400^A)*kit.J*2^170)

/-- Share bits remaining after subtracting the message and per-side communication lengths. -/
@[expose] def gap := p.n-(p.m+p.ℓ)
/-- Entropy allowance equal to one hundredth of the available slack, rounded down. -/
@[expose] def h := gap p / 100
/-- Target error exponent increased by the logarithmic input scale. -/
@[expose] def v := p.b+scale p.n
/-- Short key length of 2^150·(v+7) bits. -/
@[expose] def d := 2^150*(v p+7)
/-- Check tag length, eight times the short key length. -/
@[expose] def a := 8*d p
/-- Field tower level ⌈log₃ a⌉ chosen from the tag width. -/
@[expose] def j := level (a p)
/-- Pad and full key width equal to the field degree 2·3^j. -/
@[expose] def e := deg (j p)
/-- Index block width allowing ℓ communicated bits and 24h bits of slack. -/
@[expose] def q := p.ℓ + 24*h p
/-- Internal message width after adding 4h auxiliary bits. -/
@[expose] def m := p.m + 4*h p
/-- Data block width remaining after reserving the index block and pad. -/
@[expose] def x := p.n - (q p + e p)
/-- Total index width for the two independently seeded response hashes. -/
@[expose] def r := 2*(kit.C*(v p+7)*readRatio (v p+7) p.n)

/-- Joint seed parameters for three field words, one change and error 2^(−16a). -/
@[expose] def request : Seed :=
  ⟨p.n+p.n,h p,16*a p,e p+(e p+e p),1,0⟩

theorem twenty : 20 ≤ v p := by unfold v scale; omega
theorem dpos : 1 ≤ d p := by unfold d; omega
theorem field : 2*a p ≤ e p ∧ e p ≤ 6*(a p+1) := ⟨large _,small _⟩
theorem gap_le : gap p ≤ p.n := Nat.sub_le _ _

theorem price : (request p).price ≤ 2^170*v p := by
  have s := Bill.stretch (n := p.n) (n' := p.n+p.n) le_rfl
  have t : scale p.n ≤ v p := Nat.le_add_left _ _
  have e₀ := (field p).2
  have w := twenty p
  have z : Nat.clog 2 (2*(1+1)) = 2 := by decide
  change (scale (p.n+p.n)+16*a p+(e p+(e p+e p)))*(1+1)^4*
    Nat.clog 2 (2*(1+1)) ≤ _
  rw [z]
  unfold a d at e₀ ⊢
  omega

theorem cost_pos : 1 ≤ cost kit := by unfold cost; omega

end Spec

end PolylogExtractors.SplitState

end

/-! ## Paying for the pair seed and the shared long index -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Spec
open JointCells
variable {A : ℕ} {kit : Kit A} {p : Params} (w : Room A (cost kit) p)
include w

theorem dominates : 2^180 * v p ≤ gap p := by
  have b := Bill.base w.2.2.2 (gap_le p)
  exact (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans b

theorem enough : 1000*a p ≤ h p := by
  have x := dominates w
  have y := twenty p
  unfold h a d
  omega

theorem index (ha : 1 ≤ A) : 16*r kit p ≤ h p := by
  have w₁ : 10 ≤ 3200 * kit.C := by have := kit.hc; omega
  have w₂ : (3200*kit.C)^2*(v p+7) ≤ cost kit*v p := by
    calc
      _ ≤ (3200*kit.C)^2*(2*v p) := Nat.mul_le_mul_left _ (by have := twenty p; omega)
      _ = (3200*kit.C)^2*2*v p := by rw [mul_assoc _ 2]
      _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _))
  have t := Bill.ratio ha w.2.2.2 (gap_le p) (by omega : 1 ≤ v p+7) w₁ w₂
  rw [h,Nat.le_div_iff_mul_le (by decide : 0 < 100)]
  refine le_trans ?_ t
  unfold r
  exact le_of_eq (by ring)

theorem budget : sufficient A (request p).n (request p).k (request p).ρ
    (kit.J * (request p).price) := by
  have u : 200 ≤ gap p := by have := dominates w; have := twenty p; omega
  refine Charge.reduce u ?_ w.2.2.2
  calc
    _ ≤ (3200+200*400^A)*(kit.J*(2^170*v p)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (price p))
    _ = (3200+200*400^A)*kit.J*2^170*v p := by rw [mul_assoc,mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))

/-- The seed request certified admissible by the available slack. -/
@[expose] def seed (w : Room A (cost kit) p) : JointCases A kit.J :=
  ⟨request p,by
    have := (field p).1
    have := dpos p
    have := gap_le p
    have b := budget w
    have hn := w.2.2.1
    refine ⟨?_,?_,?_,?_,b⟩
    all_goals dsimp only [request,h,a] at *; omega⟩

end Spec

end PolylogExtractors.SplitState

end

/-! # Room in each block after the auxiliary message bits -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Spec
open JointCells
variable {A : ℕ} {kit : Kit A} {p : Params} (w : Room A (cost kit) p)
include w

theorem space :
    m p + a p + 70*h p ≤ x p ∧ x p + q p + e p = p.n := by
  have b := enough w
  have t := (field p).2
  have c := w.2.2.1
  have u : 1 ≤ a p := by have := dpos p; unfold a; omega
  unfold x q m
  unfold h gap at *
  omega

theorem payload : m p ≤ p.n ∧ q p ≤ p.n ∧ 16*(v p+7) ≤ h p := by
  obtain ⟨u,b⟩ := space w
  have t := enough w
  unfold a d at t
  omega

/-- Internal state and response dimensions with room for the check bits and short key. -/
@[expose] def format (w : Room A (cost kit) p) : Format where
  x := x p
  q := q p
  e := e p
  d := d p
  r := r kit p
  m := m p
  a := a p
  head := by have := (space w).1; have := w.1; unfold m at *; omega
  fits := (Nat.le_add_right _ _).trans (space w).1
  seed := by have := (field p).1; unfold a at *; omega

theorem ambient : p.n = (format w).n := (space w).2.symm

theorem valid (ha : 1 ≤ A) : Index.Valid kit (format w) (h p) (v p) := by
  have l : x p + q p ≤ p.n := by have := (space w).2; omega
  have sc : scale (x p+q p) ≤ scale p.n :=
    Nat.add_le_add_left (Nat.clog_mono_right 2 (Nat.mul_le_mul_left 2 l)) 20
  refine ⟨?_,(payload w).2.2,?_,?_,?_,le_rfl,?_,index w ha⟩
  · exact sc.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))
  · change 3*h p ≤ q p
    unfold q
    omega
  · change 3*h p ≤ m p+a p
    unfold m
    omega
  · change m p+a p+h p ≤ x p
    have := (space w).1
    omega
  · change kit.C*(v p+7)*readRatio (v p+7) (x p+q p) ≤ r kit p / 2
    rw [r,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact Nat.mul_le_mul_left _ (Admit.mono_ratio l)

end Spec

end PolylogExtractors.SplitState

end

/-! ## The field size and the two calls to the same pair program -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

theorem Salt.build_check {p : Format} {j A h v : ℕ} {a : JointCells.Kit A}
    (c : p.e = Tower.deg j) (G : Salt.Kit p) (b : Index.Valid a p h v) (Φ : Salt.Check p)
    (x y : Word p.m) : (Salt.build c G b Φ).check x y = Φ x y := rfl

namespace Spec
open JointCells
variable {A : ℕ} {kit : Kit A} {p : Params} (w : Room A (cost kit) p)
include w

theorem salt_room : Salt.Room (format w) (j p) (h p) := by
  have b := enough w
  obtain ⟨u,t⟩ := field p
  have ap : 8 ≤ a p := by have := dpos p; unfold a; omega
  refine ⟨?_,?_,?_⟩
  · change 2*e p+2 ≤ 15*a p
    omega
  · change 2*e p+1+16*a p ≤ 2*h p
    omega
  change (2*(x p:ℝ)+3)/2^e p ≤ 1/(2:ℝ)^a p
  have g : 2*x p+3 ≤ 2^a p := by
    have n := (space w).2
    have z := w.2.2.1
    have i : 2 + Nat.clog 2 (2*p.n) ≤ a p := by unfold a d v scale; omega
    refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 2) i)
    rw [pow_add]
    have := Nat.le_pow_clog (by decide : 1 < 2) (2*p.n)
    omega
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right (show 2*(x p:ℝ)+3 ≤ 2^a p by exact_mod_cast g)
    (by positivity)).trans (by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega))

/-- Apply the joint seed map after padding or truncating each input to n bits. -/
@[expose] def padded (w : Room A (cost kit) p) {l : ℕ} (u v : Word l) : Word
    ((format w).e+((format w).e+(format w).e)) :=
  kit.G (seed w) (window (p.n+p.n) 0 (Fin.append (window p.n 0 u) (window p.n 0 v)))

theorem pair {l : ℕ} (hl : l ≤ p.n) :
    Exposed.Pair (padded w (l := l)) (h p) (16*(format w).a) :=
  Exposed.pair_pad (seed w).val (n := p.n) rfl (kit.law _) le_rfl hl

/-- First a bits of the joint seed on both bodies, used to check tags. -/
@[expose] def check (w : Room A (cost kit) p) (u v : Word (format w).m) :=
  window (format w).a 0 (padded w u v)

/-- Assemble the field key, index maps, crossed reads and check into one decoder machine. -/
@[expose] def box (w : Room A (cost kit) p) (ha : 1 ≤ A) :
    Machine (format w) := Salt.build (j := j p) rfl (padded w) (valid w ha) (check w)

theorem salt_law (ha : 1 ≤ A) :
    KeyLaw (p := format w) (box w ha).key (h p) :=
  Salt.machine_security (j := j p) (p := format w) (G := padded w
    (l := (format w).q)) (valid w ha) rfl (salt_room w)
    (pair w (payload w).2.1) (check w)

theorem check_law (ha : 1 ≤ A) : (box w ha).CheckLaw (h p) := by
  have c (x y : Word (format w).m) : (box w ha).check x y = check w x y := by
    exact Salt.build_check (p := format w) (j := j p) (Eq.refl (e p))
      (padded w) (valid w ha) (check w) x y
  refine Machine.check_ok (B := box w ha) (F := padded w (l := (format w).m))
    (pair w (payload w).1).right ?_ ?_ ?_
  · change 1 ≤ a p
    have := dpos p
    unfold a
    omega
  · change a p ≤ e p+(e p+e p)
    have := (field p).1
    omega
  intro x y
  rw [c,check]

end Spec

end PolylogExtractors.SplitState

end

/-! ## Space for the message and for the comparison transcripts -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

/-- Regularity, security and space bounds needed for c bits of communication per side. -/
structure Primed (B : Machine p) (h v c : ℕ) : Prop where
  regular : B.Regular
  clean : B.Clean h v
  key : KeyLaw (p := p) B.key h
  check : B.CheckLaw h
  depth : 1000*p.a ≤ h
  prec : p.d+p.d+5+v ≤ p.a
  narrow : p.e ≤ 6*(p.a+1)
  spare : 16*p.r ≤ h
  long : p.M+70*h ≤ p.x
  room : c+24*h ≤ p.q

namespace Primed
variable {c : ℕ} (z : B.Primed h v c)
include z

theorem fine : v ≤ p.a := by have := z.prec; omega
theorem deep : 3*p.a ≤ h := by have := z.depth; omega
theorem level : 16*(v+3) ≤ h := by have := z.depth; have := z.prec; omega

theorem ready : Views z.regular (c+20*h) (2*(1/(2:ℝ)^v) + 2*(1/(2:ℝ)^p.a)) := by
  have := z.depth
  have := z.long
  have := z.room
  intro T _ H F L W x
  exact z.clean.views (c := c+20*h) z.regular (by omega) (by omega) L W x

end Primed
end Machine

namespace Spec
open JointCells

theorem primed {A : ℕ} {kit : Kit A} {p : Params} (w : Room A (cost kit) p) (ha : 1 ≤ A) :
    (box w ha).Primed (h p) (v p) p.ℓ := by
  have V := valid w ha
  have i := V.spare
  have e := V.entropy
  have r : (box w ha).Regular := ⟨by have := V.wide; omega, by omega, V.T_ok.1, V.T_onto⟩
  exact ⟨r,Machine.clean_of_valid V rfl rfl,salt_law w ha,check_law w ha,
    enough w,by change d p + d p + 5 + v p ≤ a p; unfold a d; omega,
    (field p).2,i,(space w).1,le_rfl⟩

end Spec

end PolylogExtractors.SplitState

end

/-! ## An arbitrary pair of independent high-entropy blocks almost always rejects -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

variable {c : ℕ}

/-- Indicator that both responses pass the check at the actual key. -/
@[expose] def success (B : Machine p) (i j : p.State) :=
  B.pass (B.answerAt (B.key i j) i j) (B.answerAt (B.key i j) j i)

theorem success_le (B : Machine p) (i j : p.State) : B.success i j ≤ 1 := B.pass_le _ _
theorem success_nonneg (B : Machine p) (i j : p.State) : 0 ≤ B.success i j := B.pass_nonneg _ _

namespace Primed
variable (z : B.Primed h v c)
include z

theorem price : (2:ℝ)^p.d * (1/(2:ℝ)^p.a) ≤ 1/(2:ℝ)^v := by
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by have := z.prec; omega)

theorem reject
    (a : Source μ 0) (b : Source ν 0)
    (x : entropy (p := p) μ (6*h)) (y : entropy (p := p) ν (6*h)) :
    mean μ ν B.success ≤ 20*(1/(2:ℝ)^v) := by
  have e : p.r+p.a ≤ 3*h := by have := z.spare; have := z.depth; omega
  have left := Reject.alarm_sum B z.clean z.key a b x y e
  have f : KeyLaw (p := p) (fun i j => B.key j i) h := ⟨z.key.left,z.key.right⟩
  have right := Reject.alarm_sum B z.clean f b a y x e
  rw [Mean.swap] at right
  have t := add_le_add (add_le_add left right) (Reject.residue_sum B a b z.check z.deep)
  rw [← Mean.add,← Mean.add] at t
  refine (Mean.mono a b (fun i j => Reject.pay B μ ν h (B.key i j) i j)).trans (t.trans ?_)
  linarith only [z.price,Vary.cheaper (a := v) (b := h) (by have := z.level; omega)]

end Primed
end Machine

end PolylogExtractors.SplitState

end

/-! ## Pairwise sampling in a random table -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

variable {n m a b ℓ : ℕ}

variable {I G : Type} [Fintype I] [Fintype G] [AddCommGroup G]

/-- Resampling one coordinate independently is measure preserving. -/
theorem resample (i : I) (f : (I → G) → ℝ) :
    avg f = avg fun w : I → G => avg fun z => f (Function.update w i z) := by
  let δ := fun z : G => Function.update (0 : I → G) i z
  have eq (z : G) (w : I → G) :
      (Equiv.addRight (δ z)) w = Function.update w i (w i + z) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [δ]
    · simp [δ, h]
  calc
    _ = avg (fun _ : G => avg f) := (Avg.const _).symm
    _ = avg (fun z : G => avg fun w => f ((Equiv.addRight (δ z)) w)) :=
      Avg.cong fun z => (Avg.reindex (Equiv.addRight (δ z)) f).symm
    _ = _ := by
      rw [Avg.interchange]
      apply Avg.cong
      intro w
      simp only [eq]
      exact Avg.reindex (Equiv.addLeft (w i)) (fun z => f (Function.update w i z))

theorem eval_one (i : I) (f : G → ℝ) :
    avg (fun w : I → G => f (w i)) = avg f := by
  rw [resample i]
  simp only [Function.update_self, Avg.const]

theorem eval_two {i j : I} (h : i ≠ j) (f : G → G → ℝ) :
    avg (fun w : I → G => f (w i) (w j)) = avg (fun x => avg (f x)) := by
  rw [resample j]
  simp only [Function.update_self, Function.update_of_ne h]
  exact eval_one i (fun x => avg (f x))

/-- A fixed set captures its fraction of the messages. -/
theorem avg_hit (A : Finset (Word m)) :
    avg (fun z => if z ∈ A then (1:ℝ) else 0) = (A.card : ℝ) / 2^m := by
  rw [avg, TV.card, Nat.cast_pow, Nat.cast_ofNat, ← sum_filter]
  simp

theorem collision (i j : I) :
    avg (fun w : I → Word m => if w i = w j then (1:ℝ) else 0) ≤
      (if i = j then 1 else 0) + 1 / 2^m := by
  by_cases h : i = j
  · subst j
    simp only [↓reduceIte, Avg.const]
    exact le_add_of_nonneg_right (by positivity)
  rw [eval_two h (fun x y : Word m => if x = y then 1 else 0), ite_eq_right h, zero_add]
  apply le_of_eq
  calc
    _ = avg (fun _ : Word m => (1:ℝ) / 2^m) := by
      apply Avg.cong
      intro x
      simpa [eq_comm] using avg_hit ({x} : Finset (Word m))
    _ = _ := Avg.const _

end PolylogExtractors.SplitState

end

/-! ## A short label for testing a list of unlikely values -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Bucket
variable {X : Type} [Fintype X] {μ : X → ℝ} {m k z : ℕ} {P : X → Word m}

/-- Arbitrary map assigning a z-bit bucket label to each m-bit value. -/
abbrev Key (m z : ℕ) := Word m → Word z

/-- Reveal the bucket of a light value and mark all heavy values alike. -/
@[expose] def token (μ : X → ℝ) (P : X → Word m) (g : Key m z) (x : X) :=
  if x ∈ Heavy.rest μ P z then some (g (P x)) else none

/-- Indicator that a light value shares its bucket with some candidate in V. -/
@[expose] def hit (μ : X → ℝ) (P : X → Word m) (g : Key m z) (V : Finset (Word m))
    (x : X) : ℝ :=
  if token μ P g x ∈ V.image (some ∘ g) then 1 else 0

theorem signal (μ : X → ℝ) (P : X → Word m) (g : Key m z) (V : Finset (Word m)) :
    unitTest (hit μ P g V) := by
  intro x
  rw [hit]
  split <;> norm_num

theorem found (μ : X → ℝ) (P : X → Word m) (g : Key m z) {V : Finset (Word m)}
    {x : X} (a : x ∈ Heavy.rest μ P z) (b : P x ∈ V) : hit μ P g V x = 1 := by
  rw [hit,token,ite_eq_left a]
  exact ite_eq_left (mem_image.mpr ⟨_,b,rfl⟩)

theorem one (μ : X → ℝ) (P : X → Word m) (g : Key m z) (V : Finset (Word m)) (x : X) :
    hit μ P g V x ≤ ∑ u ∈ V, if x ∈ Heavy.rest μ P z then
      (if g (P x) = g u then (1:ℝ) else 0) else 0 := by
  have h (u : Word m) (_ : u ∈ V) : (0:ℝ) ≤
      if x ∈ Heavy.rest μ P z then (if g (P x) = g u then (1:ℝ) else 0) else 0 :=
    by split_ifs <;> norm_num
  rw [hit]
  split
  · next e =>
    obtain ⟨u,hu,e⟩ := mem_image.mp e
    rw [Function.comp_apply,token] at e
    split at e
    · next j =>
      refine le_trans ?_ (single_le_sum h hu)
      rw [ite_eq_left j,ite_eq_left (Option.some.inj e).symm]
    contradiction
  exact sum_nonneg h

end Bucket

end PolylogExtractors.SplitState

end
