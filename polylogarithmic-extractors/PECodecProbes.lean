module

public import PECodecConflict

public section
noncomputable section

open PolylogExtractors.Compression renaming ind → event

/-! # A partition into independent classes -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Lottery.Reads
variable {I : Type} {t : ℕ} (d : Reads I t)

/-- A coloring separates each position in s from every position it reads within s. -/
@[expose] def Proper (s : Finset I) (f : I → Fin (2*t+1)) :=
  ∀ i ∈ s, ∀ j ∈ s, j ∈ d.refs i → f i ≠ f j

theorem colour (s : Finset I) : ∃ f, d.Proper s f := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with e|p
    · exact ⟨fun _ => 0,fun i hi => False.elim (by simp [e] at hi)⟩
    obtain ⟨i,u,b⟩ := d.sparse s p
    obtain ⟨f,r⟩ := ih (s.erase i) (erase_ssubset u)
    obtain ⟨c,h⟩ := d.free s i b f
    refine ⟨Function.update f i c,?_⟩
    intro x hx y hy v
    by_cases a : x = i
    · subst x
      have n : y ≠ i := fun e => d.other i (e ▸ v)
      rw [Function.update_self,Function.update_of_ne n]
      exact (h y hy (Or.inr v)).symm
    rw [Function.update_of_ne a]
    by_cases e : y = i
    · subst y
      rw [Function.update_self]
      exact h x hx (Or.inl v)
    rw [Function.update_of_ne e]
    exact r _ (mem_erase.mpr ⟨a,hx⟩) _ (mem_erase.mpr ⟨e,hy⟩) v

/-- No position in s reads another position within s. -/
@[expose] def Free (s : Finset I) := ∀ i ∈ s, ∀ j ∈ s, j ∉ d.refs i

theorem partition [Fintype I] :
    ∃ f : I → Fin (2*t+1), ∀ c, d.Free (univ.filter fun i => f i = c) := by
  obtain ⟨f,h⟩ := d.colour univ
  exact ⟨f,fun _ i x j y r => h i (mem_univ _) j (mem_univ _) r
    ((mem_filter.mp x).2.trans (mem_filter.mp y).2.symm)⟩

end Lottery.Reads

end PolylogExtractors.SplitState

end

/-! ## The exponential moment of a single centered count -/

section

open Classical Finset

namespace PolylogExtractors.SplitState

namespace Lottery
open Real
variable {m : ℕ} {θ : ℝ}

/-- Real-valued indicator that the current label equals the target z. -/
@[expose] def hit (z x : Word m) : ℝ := if x = z then 1 else 0

theorem hit_mean (z : Word m) : avg (hit z) = 1/(2:ℝ)^m := by
  unfold hit
  simpa using avg_hit ({z} : Finset (Word m))

theorem exp_linear (θ : ℝ) (z x : Word m) :
    exp (θ * hit z x) = 1 + hit z x * (exp θ - 1) := by
  by_cases e : x = z <;> simp [hit,e]

theorem single_exp (z : Word m) (h : 0 ≤ θ) (u : θ ≤ 1) :
    avg (fun x => exp (θ * (hit z x - 1/(2:ℝ)^m))) ≤ exp (θ^2 / 2^m) := by
  have v := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le
    (show |θ| ≤ 1 by rwa [abs_of_nonneg h]))
  simp only [mul_sub θ,exp_sub,exp_linear,Avg.div,Avg.add,Avg.const,Avg.mulc,hit_mean]
  rw [div_le_iff₀ (exp_pos _),← exp_add]
  have e := mul_le_mul_of_nonneg_left v (show 0 ≤ 1/(2:ℝ)^m by positivity)
  refine le_trans ?_ (add_one_le_exp _)
  rw [show θ^2 / 2^m = θ^2 * (1/(2:ℝ)^m) by ring]
  linarith only [e]

end Lottery

end PolylogExtractors.SplitState

end

/-! ## A test may read other labels but never its own -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Lottery
open Real
variable {I : Type} {m t : ℕ} {θ ε : ℝ}

/-- Selection events at each position determined by at most t other labels. -/
structure Test (I : Type) (m t : ℕ) where
  /-- Dependency sets specifying which other labels each position may inspect. -/
  d : Reads I t
  /-- Event selecting position i from the allowed neighboring labels. -/
  on : (I → Word m) → I → Prop
  local_on : ∀ i u v, (∀ j ∈ d.refs i, u j = v j) → (on u i ↔ on v i)

namespace Test
variable (T : Test I m t) (z : Word m)

/-- Centered target-label indicator at a selected position, zero elsewhere. -/
@[expose] def term (u : I → Word m) (i : I) :=
  if T.on u i then hit z (u i) - 1 / 2^m else 0

theorem fixed (u : I → Word m) (i j : I) (h : i ∉ T.d.refs j) (x : Word m) :
    T.on (Function.update u i x) j ↔ T.on u j := by
  refine T.local_on j _ _ fun k e => ?_
  exact Function.update_of_ne (fun w : k = i => h (w ▸ e)) _ _

theorem conditional (u : I → Word m) (i : I) (h : 0 ≤ θ) (l : θ ≤ 1) :
    avg (fun x => exp (θ * T.term z (Function.update u i x) i)) ≤ exp (θ^2 / 2^m) := by
  simp only [term,T.fixed u i i (T.d.other i),Function.update_self]
  by_cases e : T.on u i
  · simp only [e,↓reduceIte]
    exact single_exp z h l
  simp only [e,↓reduceIte,mul_zero,exp_zero,Avg.const]
  exact one_le_exp_iff.mpr (by positivity)

theorem preserved (u : I → Word m) (i : I) (x : Word m) (s : Finset I)
    (e : i ∉ s) (f : T.d.Free (insert i s)) :
    ∑ j ∈ s, T.term z (Function.update u i x) j = ∑ j ∈ s, T.term z u j := by
  refine sum_congr rfl fun j hj => ?_
  have r : j ≠ i := fun q => e (q ▸ hj)
  have w := f j (mem_insert_of_mem hj) i (mem_insert_self i s)
  simp only [term,T.fixed u i j w,Function.update_of_ne r]

end Test
end Lottery

end PolylogExtractors.SplitState

end

/-! ## An exponential moment on each independent class -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Lottery
open Real
variable {I : Type} {m t : ℕ} {θ ε : ℝ}

namespace Test
variable [Fintype I] (T : Test I m t) (z : Word m)

theorem exp_class (s : Finset I) (f : T.d.Free s) (h : 0 ≤ θ) (l : θ ≤ 1) :
    avg (fun u => exp (θ * ∑ j ∈ s, T.term z u j)) ≤
      exp (s.card * (θ^2 / 2^m)) := by
  induction s using Finset.induction_on with
  | empty => simp [Avg.const]
  | @insert i s e ih =>
    have b := ih (fun x hx y hy => f x (mem_insert_of_mem hx) y (mem_insert_of_mem hy))
    rw [card_insert_of_notMem e,Nat.cast_add,Nat.cast_one,add_mul,one_mul,exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right b (exp_pos _).le)
    rw [resample i,← Avg.mulc]
    refine Avg.mono fun u => ?_
    simp only [sum_insert e,T.preserved z u i _ s e f,mul_add,exp_add,Avg.mulc]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (T.conditional z u i h l) (exp_pos _).le

theorem exp_all (s : Finset I) (f : T.d.Free s) (h : 0 ≤ θ) (l : θ ≤ 1) :
    avg (fun u => exp (θ * ∑ j ∈ s, T.term z u j)) ≤
      exp (Fintype.card I * (θ^2 / 2^m)) := by
  refine (T.exp_class z s f h l).trans (exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ s)) (by positivity)

end Test
end Lottery

end PolylogExtractors.SplitState

end

/-! ## Finite union bounds and the exponential tail for one class -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Lottery
open Real
variable {I : Type} {m t : ℕ} {θ ε : ℝ}

theorem event_mono {P Q : Prop} (h : P → Q) : event P ≤ event Q := by
  by_cases e : P
  · simp [event,e,h e]
  unfold event
  rw [ite_eq_right e]
  split <;> norm_num

theorem union_bound {J : Type} [Fintype J] [Fintype I]
    (P : I → J → Prop) {δ : ℝ} (h : ∀ j, avg (fun i => event (P i j)) ≤ δ) :
    avg (fun i => event (∃ j, P i j)) ≤ Fintype.card J * δ := by
  have a := sum_le_sum (s := univ) (fun j _ => h j)
  rw [sum_const,nsmul_eq_mul,card_univ,← Avg.sum] at a
  refine le_trans (Avg.mono ?_) a
  intro i
  by_cases e : ∃ j, P i j
  · obtain ⟨j,hj⟩ := e
    refine le_trans ?_ (single_le_sum (f := fun j => event (P i j))
      (fun k _ => (Compression.unit _).1) (mem_univ j))
    exact event_mono (fun _ => hj)
  rw [event,ite_eq_right e]
  exact sum_nonneg fun _ _ => (Compression.unit _).1

namespace Test
variable [Fintype I] (T : Test I m t) (z : Word m)

theorem class_tail (s : Finset I) (f : T.d.Free s) (h : 0 ≤ θ) (l : θ ≤ 1) (r : ℝ) :
    avg (fun u => event (r < ∑ j ∈ s, T.term z u j)) ≤
      exp (Fintype.card I * (θ^2 / 2^m) - θ*r) := by
  rw [exp_sub,le_div_iff₀ (exp_pos _),← Avg.mulc]
  refine le_trans (Avg.mono ?_) (T.exp_all z s f h l)
  intro u
  unfold event
  split
  · next e =>
    rw [one_mul]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left e.le h)
  rw [zero_mul]
  exact (exp_pos _).le

end Test
end Lottery

end PolylogExtractors.SplitState

end

/-! ## One-sided deviation for the complete test -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Lottery
open Real
variable {I : Type} {m t : ℕ} {θ ε : ℝ}

/-- The 2t+1 colors sufficient to separate all read dependencies. -/
@[expose] def colours (t : ℕ) := 2*t+1

/-- Deviation exponent for q positions after separating dependencies by color. -/
@[expose] def margin (q m t : ℕ) (ε : ℝ) :=
  q * ε^2 / (4*(colours t : ℝ)^2*2^m)

theorem colours_one (t) : 1 ≤ (colours t : ℝ) := by
  exact_mod_cast Nat.succ_pos (2*t)

theorem large_class [Fintype I] (f : I → Fin (colours t)) (v : I → ℝ) (r : ℝ)
    (h : r < ∑ i, v i) :
    ∃ c, r / colours t < ∑ i ∈ univ.filter (fun i => f i = c), v i := by
  by_contra! e
  have p : (colours t : ℝ) ≠ 0 := by have := colours_one t; linarith
  have a := sum_le_sum (s := univ) fun c _ => e c
  rw [sum_fiberwise,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,
    mul_div_cancel₀ _ p] at a
  exact h.not_ge a

namespace Test
variable [Fintype I] (T : Test I m t) (z : Word m)

/-- Selected excess occurrences of z total at most ε times its nominal global count. -/
@[expose] def good (u : I → Word m) (ε : ℝ) :=
  (∑ i, T.term z u i) ≤ ε * Fintype.card I / 2^m

theorem tail (h : 0 ≤ ε) (l : ε ≤ 1) :
    avg (fun u => event (¬T.good z u ε)) ≤
      (colours t : ℝ) * exp (-margin (Fintype.card I) m t ε) := by
  obtain ⟨f,q⟩ := T.d.partition
  let r : ℝ := ε * Fintype.card I / 2^m
  let P := fun u c => r / colours t <
    ∑ i ∈ univ.filter (fun i => f i = c), T.term z u i
  have a := colours_one t
  have e : 0 < (colours t : ℝ) := by linarith
  let θ := ε / (2*colours t)
  have hθ : 0 ≤ θ := by unfold θ; positivity
  have lθ : θ ≤ 1 := by
    unfold θ
    rw [div_le_iff₀ (by positivity)]
    linarith
  have o (c) : avg (fun u => event (P u c)) ≤ exp (-margin (Fintype.card I) m t ε) := by
    refine (T.class_tail z _ (q c) hθ lθ (r / colours t)).trans_eq ?_
    congr 1
    unfold θ r margin
    field_simp
    ring
  refine le_trans (Avg.mono ?_) (by simpa only [Fintype.card_fin,colours] using union_bound P o)
  exact fun u => event_mono (fun v => large_class f (T.term z u) r (lt_of_not_ge v))

end Test
end Lottery

end PolylogExtractors.SplitState

end

/-! ## A regular labeling meeting every test in a prescribed finite family -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Lottery
open Real
variable {I : Type} {m t : ℕ} {θ ε : ℝ}

/-- The combined tail bound for j tests is smaller than the balanced-labeling probability
guarantee. -/
@[expose] def room (q m t j : ℕ) (ε : ℝ) :=
  (((q+1)^(2^m)*j*colours t : ℕ) : ℝ) < exp (margin q m t ε)

theorem select [Fintype I] {J : Type} [Fintype J] {r : ℕ}
    (tests : J → Test I m t) (labels : J → Word m)
    (eq : Fintype.card I = 2^m*r)
    (h : 0 ≤ ε) (l : ε ≤ 1) (w : room (Fintype.card I) m t (Fintype.card J) ε) :
    ∃ u : I → Word m, Balanced r u ∧ ∀ j, (tests j).good (labels j) u ε := by
  have count : Fintype.card I = Fintype.card (Word m) * r := by rwa [TV.card]
  have p := balanced_probability count
  rw [TV.card] at p
  let P := fun (u : I → Word m) (j : J) => ¬(tests j).good (labels j) u ε
  have e := union_bound P (fun j => (tests j).tail (labels j) h l)
  by_contra! ne
  have v : ∀ u : I → Word m, event (Balanced r u) ≤ event (∃ j, P u j) :=
    fun u => event_mono (fun b => ne u b)
  have q := p.trans (mul_le_mul_of_nonneg_left ((Avg.mono v).trans e) (by positivity))
  unfold room at w
  push_cast at w
  rw [exp_neg,← mul_assoc,← mul_assoc,← div_eq_mul_inv,
    le_div_iff₀ (exp_pos _),one_mul] at q
  exact w.not_ge q

end Lottery

end PolylogExtractors.SplitState

end

/-! ## Encoding the tests to which the random labeling is subjected -/

section

open Classical Finset

namespace PolylogExtractors.SplitState
namespace Lottery
variable {n m ℓ t : ℕ}

/-- Batch plan, observable event and message whose frequency is tested. -/
abbrev Probe (n m ℓ t : ℕ) := Plan n ℓ t × Finset (Output m ℓ t) × Word m

/-- A decoder returning the assigned label at every state pair without rejection. -/
@[expose] def fullDecoder (u : WordPair n → Word m) : Decoder n m := fun s => some (u s)

/-- Distinct pairs read by the batch, excluding the original pair. -/
@[expose] def edges (J : Plan n ℓ t) : Reads (WordPair n) t where
  refs s := (univ.image (goal J s)).erase s
  short s := (card_le_card (erase_subset _ _)).trans
    (card_image_le.trans (by rw [card_univ,Fintype.card_fin]))
  other s := notMem_erase _ _

theorem agree (J : Plan n ℓ t) (s : WordPair n) (u v : WordPair n → Word m)
    (h : ∀ j ∈ (edges J).refs s, u j = v j) :
    observe (fullDecoder u) J s = observe (fullDecoder v) J s := by
  refine Prod.ext rfl (funext fun i => ?_)
  by_cases e : goal J s i = s
  · simp [observe,e]
  have eq := h (goal J s i) (mem_erase.mpr ⟨e,mem_image_of_mem _ (mem_univ i)⟩)
  simp only [observe,fullDecoder,eq]

/-- Select positions whose transcript and reports under the labeling satisfy the probe event. -/
@[expose] def query (j : Probe n m ℓ t) : Test (WordPair n) m t where
  d := edges j.1
  on u s := observe (fullDecoder u) j.1 s ∈ j.2.1
  local_on s u v h := by rw [agree j.1 s u v h]

/-- Finite enumeration of the local response tables used in counting probes. -/
abbrev sheets (n ℓ t : ℕ) : Fintype (Sheet n ℓ t) := inferInstance
attribute [local instance] sheets

theorem side_size (n ℓ t : ℕ) :
    Fintype.card (Sheet n ℓ t) = ((2^ℓ*(2^n)^t)^(2^ℓ))^(2^n) := by
  unfold Sheet
  simp only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,ZMod.card]

theorem plan_size (n ℓ t : ℕ) :
    Fintype.card (Plan n ℓ t) = Fintype.card (Sheet n ℓ t)^2 := by
  rw [Fintype.card_prod,sq]

theorem subsets (m ℓ t : ℕ) : Fintype.card (Finset (Output m ℓ t)) =
    2^Fintype.card (Output m ℓ t) :=
  Fintype.card_finset

theorem good_labels {r : ℕ} {ε : ℝ}
    (eq : Fintype.card (WordPair n) = 2^m*r) (h : 0 ≤ ε) (l : ε ≤ 1)
    (w : room (Fintype.card (WordPair n)) m t (Fintype.card (Probe n m ℓ t)) ε) :
    ∃ u : WordPair n → Word m, Balanced r u ∧
      ∀ j : Probe n m ℓ t, (query j).good j.2.2 u ε :=
  select query (fun j => j.2.2) eq h l w

end Lottery

end PolylogExtractors.SplitState

end
