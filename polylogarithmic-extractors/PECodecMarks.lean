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
abbrev Probe (p : Format) := Word p.d → p.State → p.State → ℝ

@[expose] def Local (H : p.State → p.State → T) (F : Probe p) :=
  ∀ t, (∃ u : Word p.d → p.State → ℝ, (∀ s, unitTest (u s)) ∧
          ∀ x y, H x y = t → ∀ s, F s x y = u s x) ∨
        ∃ u : Word p.d → p.State → ℝ, (∀ s, unitTest (u s)) ∧
          ∀ x y, H x y = t → ∀ s, F s x y = u s y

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

@[expose] def baseProbe (F : Probe p) := avg fun s => independent p (F s)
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

theorem cheaper {X : Type} [Fintype X] {μ : X → ℝ} (a : Source μ k) (e : l ≤ k) :
    Source μ l :=
  ⟨a.1,a.2.1,fun z => (a.2.2 z).trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) e))⟩

theorem Clean.light_prefix (g : B.Clean h v) (a : Source μ 0) (b : Source ν 0)
    (x : entropy (p := p) μ (6*h)) (y : entropy (p := p) ν (6*h)) :
    B.crossed μ ν (window (3*h) 0) v :=
  g.first a b (core_source a x (by omega)) (cheaper y (by omega))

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

@[expose] def record (s : Word p.d) (x y : p.State) := (B.indexAt s x,B.indexAt s y)

theorem seen (s : Word p.d) : Budget (record B s) p.r p.r :=
  Budget.local_words _ _

@[expose] def localLaw (μ : p.State → ℝ) (s : Word p.d) (i j : Word p.r) :=
  inside μ (fibre (record B s) (i,j))

theorem reversed (ν : p.State → ℝ) (s : Word p.d) (i j : Word p.r) :
    inside ν (row (record B s) (i,j)).2 = localLaw B ν s j i := by
  unfold localLaw
  congr 1
  ext y
  simp only [row,fibre,mem_filter,mem_univ,true_and,record,Prod.mk.injEq]
  simp only [and_comm]

@[expose] def palette (μ : p.State → ℝ) (h : ℕ) (s : Word p.d) (i j : Word p.r) :=
  (Net.heavy (localLaw B μ s i j) (2*h) (Separation.read B j)).image (window (3*h) 0)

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
