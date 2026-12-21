module

public import PECodecFresh

public section
noncomputable section

/-! # Changing the seed on the opposite side of a signed comparison -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Read
variable {X Y : Type} [Fintype X] [Fintype Y]
  {μ : X → ℝ} {ν : Y → ℝ} {n d k m v : ℕ} {δ : ℝ}

theorem replace {E : Word d → Y → Word m} (s : good E ν δ) (a : Source μ 0)
    (T : X → Word d → Word m → ℝ) (ht : ∀ x r u, -1 ≤ T x r u ∧ T x r u ≤ 1) :
    (avg fun r => mean μ ν (fun x y => T x r (E r y))) -
      (avg fun r => mean μ ν (fun x _ => avg (T x r))) ≤ 2*δ := by
  have h : ∀ x r, unitTest (fun u => (T x r u + 1) / 2) := by
    intro x r u
    dsimp only
    constructor <;> linarith only [ht x r u]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (above s a _ h)
    (by norm_num : (0:ℝ) ≤ 2))
  rw [← Avg.sub,← Avg.cmul]
  refine Avg.cong fun r => ?_
  rw [← Mean.sub,← Mean.smul]
  refine Mean.congr _ _ fun x y => ?_
  rw [Avg.div,Avg.add,Avg.const]
  ring

theorem centered {Z : Type} [Fintype Z] [Nonempty Z] {f : Z → ℝ} (h : unitTest f) (z : Z) :
    -1 ≤ f z - avg f ∧ f z - avg f ≤ 1 := by
  constructor
  · linarith only [(h z).1,Avg.le (fun u => (h u).2)]
  exact (sub_le_self _ (Avg.nonneg fun u => (h u).1)).trans (h z).2

end Read

end PolylogExtractors.SplitState

end

/-! ## Applying a fresh read after disclosing one local index -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Read
variable {X Y : Type} [Fintype X] [Fintype Y]
  {μ : X → ℝ} {ν : Y → ℝ} {n d k m v : ℕ} {δ : ℝ}

variable {r l : ℕ} {U : X → Word n} {E : Word d → X → Word m}

@[expose] def robust (E : Word d → X → Word m) (U : X → Word n) (l : ℕ) (δ : ℝ) :=
  ∀ μ : X → ℝ, Source (marginalLaw μ U) l → good E μ δ

theorem disclose (s : robust E U l δ) (d₀ : 0 ≤ δ) (a : Source μ 0) (b : Source ν 0)
    (ax : Source (marginalLaw μ U) k) (e : l+(r+v) ≤ k) (G : X → Word r)
    (T : Word r → Word d → Word m → ℝ) (ht : ∀ i j, unitTest (T i j)) :
    mean μ ν (fun x _ => avg fun j => T (G x) j (E j x) - avg (T (G x) j)) ≤
      δ + 2*(1/(2:ℝ)^v) := by
  have L := Budget.left (Y := Y) (Budget.labels G (TV.card _).le)
  refine L.bound a b v d₀ (fun x _ => Avg.le fun j => (centered (ht _ _) _).2) ?_
  intro i e₁ e₂
  have h := s _ (Budget.loss a ax e₁ e) _ (ht i)
  let W := fun x (_ : Y) => avg fun j => T i j (E j x) - avg (T i j)
  refine (L.on_leaf (g := W) _ _ i ?_).le.trans ?_
  · intro x y w
    change G x = i at w
    rw [w]
  unfold W
  rw [left _ (Boxes.is_source b.1 (Budget.positive e₂))]
  simpa only [Avg.sum,Avg.cmul] using h

end Read

end PolylogExtractors.SplitState

end

/-! ## The three marginal guarantees used in the comparison -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

@[expose] def coreBits (x : p.State) : Word (p.x + p.q) := Fin.append x.1.1 x.1.2

@[expose] def rich (μ : p.State → ℝ) (k : ℕ) :=
  Source (marginalLaw μ (coreBits (p := p))) k

structure Clean (B : Machine p) (h v : ℕ) : Prop where
  slack : p.r+(v+3) ≤ h
  index : Read.robust B.indexAt (block (p := p)) (3*h) (1/(2:ℝ)^(v+2))
  full : Read.robust (fun i (x : p.State) => B.H i x.1)
    (coreBits (p := p)) (p.M+h) (1/(2:ℝ)^(v+2))
  early : Read.robust (fun i (x : p.State) => window (3*h) 0 (B.H i x.1))
    (coreBits (p := p)) (4*h) (1/(2:ℝ)^(v+2))

theorem robust_of_sound {X : Type} [Fintype X] {d n : ℕ}
    {E : Word d → Word n → Word m} {δ : ℝ} (U : X → Word n) (e : Readout.Sound E k δ) :
    Read.robust (fun i x => E i (U x)) U k δ :=
  fun μ h => Read.marginal (μ := μ) (U := U) e h

theorem clean_of_sound {E : Word p.r → Word (p.x + p.q) → Word p.M}
    (f : B.H = fun r x => E r (Fin.append x.1 x.2)) (e : p.r+(v+3) ≤ h)
    (u : Readout.Sound B.T (3*h) (1/(2:ℝ)^(v+2)))
    (g : Readout.Sound E (p.M+h) (1/(2:ℝ)^(v+2)))
    (a : Readout.Sound (fun i x => window (3*h) 0 (E i x)) (4*h) (1/(2:ℝ)^(v+2))) :
    B.Clean h v := by
  have i := robust_of_sound (block (p := p)) u
  have j := robust_of_sound (coreBits (p := p)) g
  have w := robust_of_sound (coreBits (p := p)) a
  refine ⟨e, i, ?_, ?_⟩
  · rw [f]
    exact j
  rw [f]
  exact w

theorem clean_of_valid {A : ℕ} {a : JointCells.Kit A} (w : Index.Valid a p h v)
    (f : B.T = w.T) (g : B.H = w.H) : B.Clean h v := by
  apply clean_of_sound (E := w.longRead) g (by have := w.spare; have := w.wide; omega)
    _ w.long_ok.2 w.long_first
  rw [f]
  exact w.T_ok.2

end Machine

end PolylogExtractors.SplitState

end

/-! ## The two public indices may remain visible in a crossed read -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

abbrev Lens (p : Format) (m : ℕ) := Word p.d → Word p.r → Word p.r → Word m → ℝ

@[expose] def crossed (B : Machine p) (μ ν : p.State → ℝ) (π : p.Response → Word m) (v : ℕ) :=
  ∀ T : Lens p m, (∀ s i j, unitTest (T s i j)) →
    (avg fun s => mean μ ν (fun x y =>
      T s (B.indexAt s x) (B.indexAt s y) (π (B.answerAt s x y)) -
        avg (T s (B.indexAt s x) (B.indexAt s y)))) ≤ 1/(2:ℝ)^v

theorem Clean.cross (g : B.Clean h v) (a : Source μ 0) (b : Source ν 0)
    (x : rich (p := p) μ k) (y : entropy (p := p) ν (3*h))
    (π : p.Response → Word m)
    (E : Read.robust (fun j (x : p.State) => π (B.H j x.1))
      (coreBits (p := p)) l (1/(2:ℝ)^(v+2))) (e : l+h ≤ k) :
    B.crossed μ ν π v := by
  intro T ht
  let F := fun (x : p.State) s j =>
    T s (B.indexAt s x) j (π (B.H j x.1)) - avg (T s (B.indexAt s x) j)
  have h₁ := Read.replace (g.index _ y) a F (fun _ _ _ => Read.centered (ht _ _ _) _)
  have h₂ : (avg fun s => mean μ ν (fun x _ => avg (F x s))) ≤
      1/(2:ℝ)^(v+2)+2*(1/(2:ℝ)^(v+3)) :=
    Avg.le fun s => Read.disclose E (by positivity) a b x
      (le_trans (Nat.add_le_add_left g.slack _) e) (B.indexAt s) (T s) (ht s)
  refine (sub_le_iff_le_add.mp h₁).trans ((add_le_add le_rfl h₂).trans ?_)
  rw [pow_add,pow_add]
  field_simp
  norm_num

theorem Clean.answer (g : B.Clean h v) (a : Source μ 0) (b : Source ν 0)
    (x : rich (p := p) μ (p.M+2*h)) (y : entropy (p := p) ν (3*h)) :
    B.crossed μ ν id v :=
  g.cross a b x y id g.full (by omega)

theorem Clean.first (g : B.Clean h v) (a : Source μ 0) (b : Source ν 0)
    (x : rich (p := p) μ (5*h)) (y : entropy (p := p) ν (3*h)) :
    B.crossed μ ν (window (3*h) 0) v :=
  g.cross a b x y _ g.early (by omega)

end Machine

end PolylogExtractors.SplitState

end

/-! ## Capping the deficit on each first index -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Deficit
variable {X I : Type} [Fintype X] {m : ℕ} {μ : X → ℝ} {w : X → I}

@[expose] def diff (P Q : Word m) : ℝ := 1 - (if Q = P then (2:ℝ)^m else 0)

@[expose] def bill (μ : X → ℝ) (w : X → I) (P : X → Word m) (i : I) (y : Word m) :=
  ∑ x, if w x = i then μ x * diff (P x) y else 0

@[expose] def keep (μ : X → ℝ) (w : X → I) (P : X → Word m) (i : I) (y : Word m) : ℝ :=
  if 0 ≤ bill μ w P i y then 1 else 0

@[expose] def test (μ : X → ℝ) (w : X → I) (P : X → Word m) (i : I) (y : Word m) :=
  bill μ w P i y * keep μ w P i y

theorem pay (μ : X → ℝ) (w : X → I) (P : X → Word m) (i : I) (y : Word m)
    {t : ℝ} (h : 0 ≤ t ∧ t ≤ 1) : bill μ w P i y * t ≤ test μ w P i y := by
  rw [test,keep]
  split
  · next e => exact mul_le_mul_of_nonneg_left h.2 e
  next e => exact mul_le_mul_of_nonpos_left h.1 (le_of_not_ge e)

theorem unit (a : Source μ 0) (w : X → I) (P : X → Word m) (i : I) (y : Word m) :
    0 ≤ test μ w P i y ∧ test μ w P i y ≤ marginalLaw μ w i := by
  rw [test,keep]
  split
  · next h =>
    rw [mul_one]
    refine ⟨h,sum_le_sum fun x _ => ?_⟩
    by_cases hi : w x = i
    · simp only [ite_eq_left hi]
      exact mul_le_of_le_one_right (a.1 x) (sub_le_self _ (by split <;> positivity))
    simp only [ite_eq_right hi,le_refl]
  rw [mul_zero]
  exact ⟨le_rfl,Net.marg_pos a.1 _ _⟩

theorem under [Fintype I] (μ : X → ℝ) (w : X → I) (P : X → Word m) (Q : I → Word m)
    {t : ℝ} (h : 0 ≤ t ∧ t ≤ 1) :
    (∑ x, μ x * (diff (P x) (Q (w x)) * t)) ≤ ∑ i, test μ w P i (Q i) := by
  refine le_trans (le_of_eq ?_) (sum_le_sum fun i _ => pay μ w P i (Q i) h)
  simp only [bill,sum_mul]
  rw [sum_comm (s := univ (α := I))]
  simp [ite_mul,mul_assoc]

end Deficit

end PolylogExtractors.SplitState

end

/-! ## Averaging the capped deficit uses the complementary first test -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Deficit
variable {X I : Type} [Fintype X] {m : ℕ} {μ : X → ℝ} {w : X → I}

theorem diff_score (π : Word m ≃ Word m) (P : Word m) (F : Word m → ℝ) :
    (avg fun Q => diff (π P) Q * F Q) =
      (1-F (π P)) - avg (fun Q => 1-F (π Q)) := by
  have e : (avg fun Q => (if Q = π P then (2:ℝ)^m else 0)*F Q) = F (π P) := by
    rw [avg,TV.card_real]
    simp only [ite_mul,zero_mul,sum_ite_eq',mem_univ,↓reduceIte]
    field_simp
  simp only [diff,sub_mul,one_mul,Avg.sub,Avg.const,e,Avg.reindex π F]
  ring

theorem flipped [Fintype I] (μ : X → ℝ) (w : X → I) (P : X → Word m)
    (π : Word m ≃ Word m) :
    let F := keep μ w (π ∘ P)
    (∑ i, avg (test μ w (π ∘ P) i)) =
      ∑ x, μ x * ((1-F (w x) (π (P x))) - avg (fun Q => 1-F (w x) (π Q))) := by
  let F := keep μ w (π ∘ P)
  change (∑ i, avg (fun Q => bill μ w (π ∘ P) i Q * F i Q)) = _
  simp only [← Avg.sum,bill,sum_mul]
  rw [Avg.cong (g := fun Q => ∑ x, μ x * (diff (π (P x)) Q * F (w x) Q)) ?_]
  · simp only [Avg.sum,Avg.cmul,diff_score π _ (F _)]
    rfl
  intro Q
  rw [sum_comm]
  simp [ite_mul,mul_assoc]

theorem reverse_unit (μ : X → ℝ) (w : X → I) (P : X → Word m) (i : I)
    (π : Word m ≃ Word m) : unitTest (fun Q => 1 - keep μ w (π ∘ P) i (π Q)) := by
  intro Q
  simp only [keep]
  split <;> norm_num

end Deficit

end PolylogExtractors.SplitState

end

/-! ## The two bounded tests, one for each orientation -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Separation
variable (B : Machine p) (μ : p.State → ℝ) (π : p.Response ≃ p.Response)

@[expose] def read (B : Machine p) (i : Word p.r) (x : p.State) := B.H i x.1

@[expose] def first : Lens p p.M := fun s i j P =>
  1 - Deficit.keep μ (B.indexAt s) (π ∘ read B j) i (π P)

@[expose] def second : Lens p p.M := fun s j i =>
  Deficit.test μ (B.indexAt s) (π ∘ read B j) i

theorem first_ok (s : Word p.d) (i j : Word p.r) : unitTest (first B μ π s i j) :=
  Deficit.reverse_unit μ (B.indexAt s) (read B j) i π

@[expose] def normalized : Lens p p.M := fun s j i Q =>
  second B μ π s j i Q / marginalLaw μ (B.indexAt s) i

theorem normalized_ok (a : Source μ 0) (s : Word p.d) (j i : Word p.r) :
    unitTest (normalized B μ π s j i) := by
  intro Q
  obtain ⟨x,y⟩ := Deficit.unit a (B.indexAt s) (π ∘ read B j) i Q
  exact ⟨div_nonneg x (x.trans y),div_le_one_of_le₀ y (x.trans y)⟩

theorem pay (a : Source μ 0) (s : Word p.d) (j i : Word p.r) (Q : p.Response) :
    marginalLaw μ (B.indexAt s) i * normalized B μ π s j i Q = second B μ π s j i Q := by
  obtain ⟨x,y⟩ := Deficit.unit a (B.indexAt s) (π ∘ read B j) i Q
  by_cases e : marginalLaw μ (B.indexAt s) i = 0
  · rw [e,zero_mul]
    exact le_antisymm x (y.trans e.le)
  exact mul_div_cancel₀ _ e

@[expose] def contrast (B : Machine p) (T : Lens p p.M) (s : Word p.d) (x y : p.State) :=
  T s (B.indexAt s x) (B.indexAt s y) (B.answerAt s x y) -
    avg (T s (B.indexAt s x) (B.indexAt s y))

theorem combined (s : Word p.d) (y : p.State) {t : ℝ} (h : 0 ≤ t ∧ t ≤ 1) :
    (∑ x, μ x * (Deficit.diff (π (B.answerAt s x y)) (B.answerAt s y x) * t)) ≤
      (∑ x, μ x * contrast B (first B μ π) s x y) +
      ∑ i, (second B μ π s (B.indexAt s y) i (B.H i y.1) -
        avg (second B μ π s (B.indexAt s y) i)) := by
  have e : (∑ i, avg (second B μ π s (B.indexAt s y) i)) =
      ∑ x, μ x * contrast B (first B μ π) s x y :=
    Deficit.flipped μ (B.indexAt s) (read B (B.indexAt s y)) π
  rw [sum_sub_distrib,← e,add_sub_cancel]
  exact Deficit.under μ (B.indexAt s) (π ∘ read B (B.indexAt s y)) (fun i => B.H i y.1) h

end Separation
end Machine

end PolylogExtractors.SplitState

end

/-! ## The deficit of a permutation constraint seen from one side -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Machine
variable {p : Format} {B : Machine p} {h v m l k : ℕ} {μ ν : p.State → ℝ}

namespace Separation
variable (B : Machine p) (μ : p.State → ℝ) (π : p.Response ≃ p.Response)

theorem normalized_sum (a : Source μ 0) (s : Word p.d) (y : p.State) :
    (∑ x, μ x * contrast B (normalized B μ π) s y x) =
      ∑ i, (second B μ π s (B.indexAt s y) i (B.H i y.1) -
        avg (second B μ π s (B.indexAt s y) i)) := by
  let T := normalized B μ π s (B.indexAt s y)
  refine (Compression.moved μ (B.indexAt s) (fun i => T i (B.H i y.1) - avg (T i))).trans ?_
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sub,← Avg.cmul]
  simp only [T,pay B μ π a]

theorem viewpoint (a : Source μ 0) (b : Source ν 0) (s : Word p.d)
    {F : p.State → ℝ} (h : unitTest F) :
    mean μ ν (fun x y =>
      Deficit.diff (π (B.answerAt s x y)) (B.answerAt s y x) * F y) ≤
      mean μ ν (contrast B (first B μ π) s) + mean ν μ (contrast B (normalized B μ π) s) := by
  rw [Mean.swap,Mean.swap μ ν,Mean.outer,Mean.outer,Mean.outer,← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_add,normalized_sum _ μ π a]
  exact mul_le_mul_of_nonneg_left (combined B μ π s y (h y)) (b.1 y)

theorem retained (a : Source μ 0) (b : Source ν 0)
    (x : B.crossed μ ν id v) (y : B.crossed ν μ id v)
    {F : Word p.d → p.State → ℝ} (h : ∀ s, unitTest (F s)) :
    (avg fun s => mean μ ν (fun x y =>
      Deficit.diff (π (B.answerAt s x y)) (B.answerAt s y x) * F s y)) ≤
      2 * (1/(2:ℝ)^v) := by
  refine (Avg.mono fun s => viewpoint B μ π a b s (h s)).trans ?_
  rw [Avg.add,two_mul]
  exact add_le_add (x _ (first_ok B μ π)) (y _ (normalized_ok B μ π a))

end Separation
end Machine

end PolylogExtractors.SplitState

end
