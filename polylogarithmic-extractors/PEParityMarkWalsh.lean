module

public import PEGridCount

public section
noncomputable section

/-! # Uniform moments for the three comparison tests -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic

variable {J : Type} [Fintype J] [dj : DecidableEq J] {a d t k : ℕ}
  {μ π γ : ℝ} {P : J → Word d → Prop}

/-- The hit sets may vary from column to column; only their sizes matter. -/
theorem row_law (hk : ∀ i, (univ.filter (P i)).card = k)
    (hm : μ = (k:ℝ) / 2^d) (f : ℕ → ℝ) :
    let R := Fintype.card J
    avg (fun w => f (rowCount P w)) =
      ∑ i ∈ range (R+1), (Nat.choose R i : ℝ) * μ^i * (1-μ)^(R-i) * f i := by
  have eq := Subsingleton.elim dj (fun x y => Classical.propDecidable (x = y))
  subst dj
  subst μ
  intro R
  rw [avg, Fintype.card_fun, Nat.cast_pow]
  simpa only [rowCount, Fintype.card_fun, Fintype.card_fin, ZMod.card,
    Nat.cast_pow, Nat.cast_ofNat] using count_law P k hk f

theorem uniform_binomial (ha : 1 ≤ a) (hj : Fintype.card J = 2^a)
    (hk : ∀ i, (univ.filter (P i)).card = k) (hm : μ = (k:ℝ) / 2^d)
    (hu : μ ≤ 1) (hl : (Fintype.card J:ℝ) * μ ≤ a)
    (ht : 8*a ≤ t) (hγ : 1 / (2:ℝ)^(t/2) ≤ γ) :
    |avg (fun w => (Nat.choose (rowCount P w) t : ℝ))| ≤ γ := by
  have hμ : 0 ≤ μ := by rw [hm]; positivity
  rw [abs_of_nonneg (Avg.nonneg fun _ => Nat.cast_nonneg _),
    row_law hk hm (fun j => (j.choose t : ℝ))]
  refine le_trans ?_ hγ
  simpa only [pow_one] using row_tail (J := 1) μ ha hj hμ hu hl ht le_rfl

theorem uniform_scores (ha : 1 ≤ a) (hj : Fintype.card J = 2^a)
    (hk : ∀ i, (univ.filter (P i)).card = k) (hm : μ = (k:ℝ) / 2^d)
    (hu : μ ≤ 1) (hl : (Fintype.card J:ℝ) * μ ≤ a)
    (ht : 128*a ≤ t) (ho : Odd t) (hp : π = (1-μ)^Fintype.card J) (hi : π ≤ 1/2)
    (hγ : 16 / (2:ℝ)^(t/2) ≤ γ) :
    |avg (scoreRow P t π)| ≤ γ ∧
    |avg (fun w => (scoreRow P t π w)^2)| ≤ π/(1-π) + γ := by
  have hμ : 0 ≤ μ := by rw [hm]; positivity
  subst π
  obtain ⟨m₁,m₂⟩ := ideal μ ha hj hμ hu hl ht ho hi
  let z (i : ℕ) := ((1-μ)^Fintype.card J - cut t i) / (1-(1-μ)^Fintype.card J)
  change |avg (fun w => z (rowCount P w))| ≤ γ ∧
    |avg (fun w => (z (rowCount P w))^2)| ≤ _
  rw [row_law hk hm z, abs_of_nonneg (Avg.nonneg fun _ => sq_nonneg _),
    row_law hk hm (fun i => z i ^ 2)]
  exact ⟨m₁.trans hγ, m₂.trans (add_le_add_right hγ _)⟩

end PolylogExtractors.Mosaic

end

/-! ## Truncated products on marked paths -/

section

namespace PolylogExtractors.Amplify

open Finset

variable {ι X : Type}

/-- A path discloses the local labels of the sites in increasing order. -/
@[expose] def before [LinearOrder ι] (S : Finset ι) (i : ι) := S.filter (· < i)

/-- A path passes all sequential tests. -/
@[expose] def traceOK [LinearOrder ι] (test : X → Finset ι → ι → Prop)
    (x : X) (S : Finset ι) : Prop :=
  ∀ i ∈ S, test x (before S i) i

/-- Bernoulli weight of a path. -/
@[expose] def pathWeight [Fintype ι] (μ : ℝ) (S : Finset ι) :=
  μ ^ S.card * (1-μ) ^ (Fintype.card ι - S.card)

/-- Filtered product, including the empty path. -/
@[expose] def term (good : X → Finset ι → Prop) (z : ι → X → ℝ)
    (S : Finset ι) (x : X) : ℝ := by
  classical
  exact if good x S then ∏ i ∈ S, z i x else 0

/-- The comparison polynomial. -/
@[expose] def score [Fintype ι] (good : X → Finset ι → Prop) (z : ι → X → ℝ) (t : ℕ) (μ : ℝ)
    (x : X) : ℝ := by
  classical
  exact (1 - μ) ^ Fintype.card ι *
    ∑ S ∈ (univ : Finset (Finset ι)).filter (fun S => S.card ≤ t), term good z S x

end PolylogExtractors.Amplify

end

/-! ## Tuple caps on a marked path -/

section

namespace PolylogExtractors.Amplify

open Classical Finset Boxes

variable {X ι A D C : Type} [Fintype X] {p : X → ℝ} {c ca cd : ℝ}

-- Each history that meets U lies in V. Charge the prescribed value once on that history.
private theorem last_site {T : Type} [Fintype T] [DecidableEq T] (H : X → T) (f : X → C) (z : C)
    {U V : Finset X} (hp : ∀ x, 0 ≤ p x) (hc : 0 ≤ c)
    (cap : ∀ x ∈ U, labelCap p (univ.filter fun y => H y = H x) f c x)
    (value : ∀ x ∈ U, f x = z)
    (prev : ∀ x ∈ U, ∀ y, H y = H x → y ∈ V) :
    wt p U ≤ wt p V * c := by
  unfold wt
  rw [← sum_fiberwise U H p, ← sum_fiberwise V H p, sum_mul]
  refine sum_le_sum fun u _ => ?_
  rcases (U.filter fun x => H x = u).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h, sum_empty]
    exact mul_nonneg (nn hp _) hc
  obtain ⟨hxu, rfl⟩ := mem_filter.mp hx
  refine le_trans ?_ ((cap x hxu).trans ?_)
  · apply up hp
    intro y hy
    obtain ⟨hy, he⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, he⟩, (value y hy).trans (value x hxu).symm⟩
  · apply mul_le_mul_of_nonneg_right _ hc
    apply up hp
    intro y hy
    have he := (mem_filter.mp hy).2
    exact mem_filter.mpr ⟨prev x hxu y he, he⟩

variable [LinearOrder ι] [Fintype A] [Fintype D]
  {a : ι → X → A} {d : ι → X → D} {G S : Finset ι}

-- Keep only tests at the prescribed sites. Earlier tests and values are constant
-- on each joint history before the last prescribed site.
private theorem marked_mass (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hc : 0 ≤ c) (hG : G ⊆ S) (f : ι → X → C) (z : ι → C)
    (read : ∀ i x y, a i x = a i y → d i x = d i y → f i x = f i y)
    (cap : ∀ i s x, labelCap p s (a i) ca x ∧ labelCap p s (d i) cd x → labelCap p s (f i) c x) :
    wt p (univ.filter fun x =>
      traceOK (markTest p a d ca cd) x S ∧ ∀ i ∈ G, f i x = z i) ≤ c ^ G.card := by
  let U (I : Finset ι) := univ.filter fun x =>
    ∀ i ∈ I, markTest p a d ca cd x (before S i) i ∧ f i x = z i
  suffices h : wt p (U G) ≤ c ^ G.card by
    refine (up hp ?_).trans h
    intro x hx
    obtain ⟨good, eq⟩ := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _, fun i hi => ⟨good i (hG hi), eq i hi⟩⟩
  induction G using Finset.induction_on_max with
  | empty => simp [U, wt, hs]
  | insert i G hi ih =>
    have sub : G ⊆ S := (subset_insert i G).trans hG
    have fresh : i ∉ G := fun h => lt_irrefl i (hi i h)
    rw [card_insert_of_notMem fresh, pow_succ]
    have pass (x : X) (hx : x ∈ U (insert i G)) := (mem_filter.mp hx).2 i (mem_insert_self _ _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih sub) hc)
    refine last_site (history a d (before S i)) (f i) (z i) hp hc
      (fun x hx => cap i _ x (pass x hx).1) (fun x hx => (pass x hx).2) ?_
    intro x hx y he
    refine mem_filter.mpr ⟨mem_univ _, fun j hj => ?_⟩
    have pair := history_eq_iff.mp he j (mem_filter.mpr ⟨sub hj, hi j hj⟩)
    have earlier : history a d (before S j) y = history a d (before S j) x := by
      refine history_eq_iff.mpr fun l hl => history_eq_iff.mp he l ?_
      obtain ⟨hl, hlj⟩ := mem_filter.mp hl
      exact mem_filter.mpr ⟨hl, hlj.trans (hi j hj)⟩
    obtain ⟨good, eq⟩ := (mem_filter.mp hx).2 j (mem_insert_of_mem hj)
    refine ⟨?_, (read j y x pair.1 pair.2).trans eq⟩
    simpa only [markTest, labelCap, earlier, pair.1, pair.2] using good

/-- Unnormalized mass of any prescribed address tuple on a passing path. -/
theorem marked_address_cap (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hca : 0 ≤ ca) (hG : G ⊆ S) (z : ι → A) :
    wt p (univ.filter fun x =>
      traceOK (markTest p a d ca cd) x S ∧ ∀ i ∈ G, a i x = z i) ≤ ca ^ G.card :=
  marked_mass hp hs hca hG a z (fun _ _ _ h _ => h) (fun _ _ _ h => h.1)

/-- Unnormalized mass of any prescribed data tuple on a passing path. -/
theorem marked_data_cap (hp : ∀ x, 0 ≤ p x) (hs : ∑ x, p x = 1)
    (hcd : 0 ≤ cd) (hG : G ⊆ S) (z : ι → D) :
    wt p (univ.filter fun x =>
      traceOK (markTest p a d ca cd) x S ∧ ∀ i ∈ G, d i x = z i) ≤ cd ^ G.card :=
  marked_mass hp hs hcd hG d z (fun _ _ _ _ h => h) (fun _ _ _ h => h.2)

end PolylogExtractors.Amplify

end

/-! ## Unnormalized bundle caps from sequential tests -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic
open Amplify Boxes

variable {I κ X A D : Type} [LinearOrder I] [Fintype X] [Fintype A] [Fintype D]
    {e f l d : ℕ} {p : X → ℝ} {P R : Finset I} {S : Finset X} {H : Finset κ}

private theorem bundle_power (r d e : ℕ) : bundleBound d e ^ r = bundleBound (r*d) e := by
  unfold bundleBound
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), Nat.cast_mul]
  congr 1
  ring

/-- At a step disclose d pairs of labels. The address and data
tests share a history but their caps are applied separately. -/
@[expose] def steps (p : X → ℝ) (a : I → X → A) (z : I → X → D) (d e w : ℕ) :=
  markTest p a z (bundleBound d e) (bundleBound d w)

theorem step_caps (a : I → X → A) (z : I → X → D) (u : X → κ → Site e f l)
    (size : H.card = R.card*d)
    (addr : ∀ x y, (∀ j ∈ H, (u y j).1 = (u x j).1) → ∀ i ∈ R, a i y = a i x)
    (data : ∀ x y, (∀ j ∈ H, (u y j).2 = (u x j).2) → ∀ i ∈ R, z i y = z i x)
    (hp : Source p 0) (sub : R ⊆ P)
    (hs : ∀ x ∈ S, traceOK (steps p a z d e (2*f*l)) x P) :
    BundleCaps p S H u := by
  have one (w : ℕ) : 0 ≤ bundleBound d w := by unfold bundleBound; positivity
  constructor
  · intro x
    rw [size, ← bundle_power]
    refine (up hp.1 ?_).trans (marked_address_cap (a := a) (d := z)
      (cd := bundleBound d (2*f*l)) hp.1 hp.2.1 (one e) sub (fun i => a i x))
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,hs _ (mem_filter.mp hy).1,addr x y (mem_filter.mp hy).2⟩
  intro x
  rw [size, ← bundle_power]
  refine (up hp.1 ?_).trans (marked_data_cap (a := a) (d := z)
    (ca := bundleBound d e) hp.1 hp.2.1 (one (2*f*l)) sub (fun i => z i x))
  intro y hy
  exact mem_filter.mpr ⟨mem_univ _,hs _ (mem_filter.mp hy).1,data x y (mem_filter.mp hy).2⟩

/-- Test the address and data marginals given the same cell history. -/
@[expose] def cellChecks (p : X → ℝ) (u : X → I → Site e f l) :=
  steps p (fun i x => (u x i).1) (fun i x => (u x i).2) 1 e (2*f*l)

theorem cell_caps (u : X → I → Site e f l) (hp : Source p 0) (sub : R ⊆ P)
    (hs : ∀ x ∈ S, traceOK (cellChecks p u) x P) :
    BundleCaps p S R u :=
  step_caps (d := 1) (fun i x => (u x i).1) (fun i x => (u x i).2) u
    (mul_one R.card).symm (fun _ _ h => h) (fun _ _ h => h) hp sub hs

end PolylogExtractors.Mosaic

end

/-! ## Two row paths with a common passing rectangle -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic
open Amplify

variable {I J B X : Type} [LinearOrder I] [Fintype B]
  {e f l : ℕ} {P Q R : Finset I} {p : X → ℝ}

/-- Test the two panel marginals given the previously disclosed rows' panels. -/
@[expose] def rowChecks [Fintype X] (p : X → ℝ) (z : X → Slot I J B → Site e f l) :=
  steps p (fun i x b => (z x ⟨i,.inr b⟩).1) (fun i x b => (z x ⟨i,.inr b⟩).2)
    (Fintype.card B) e (2*f*l)

variable [Fintype X]

theorem path_caps (z : X → Slot I J B → Site e f l) (hp : Source p 0)
    {S : Finset X} (sub : R ⊆ P) (hs : ∀ x ∈ S, traceOK (rowChecks p z) x P) :
    BundleCaps p S (bundles J B R) z := by
  have mem (i : I) (hi : i ∈ R) (b : B) :
      (⟨i,.inr b⟩ : Slot I J B) ∈ bundles J B R :=
    mem_sigma.mpr ⟨hi,inr_mem_disjSum.mpr (mem_univ _)⟩
  refine step_caps (d := Fintype.card B) (fun i x b => (z x ⟨i,.inr b⟩).1)
    (fun i x b => (z x ⟨i,.inr b⟩).2) z ?_ ?_ ?_ hp sub hs
  · simp only [bundles, slots_card, card_empty, card_univ, zero_add, sum_const, smul_eq_mul]
  · exact fun _ _ h i hi => funext fun b => h _ (mem i hi b)
  exact fun _ _ h i hi => funext fun b => h _ (mem i hi b)

/-- Inputs that pass the sequential tests along both paths. -/
@[expose] def crossing (test : X → Finset I → I → Prop) (P Q : Finset I) :=
  univ.filter fun x => traceOK test x P ∧ traceOK test x Q

theorem crossing_caps (z : X → Slot I J B → Site e f l) (hp : Source p 0)
    (sub : R ⊆ P ∨ R ⊆ Q) :
    BundleCaps p (crossing (rowChecks p z) P Q) (bundles J B R) z := by
  rcases sub with h|h
  · exact path_caps z hp h fun _ hi => (mem_filter.mp hi).2.1
  exact path_caps z hp h fun _ hi => (mem_filter.mp hi).2.2

theorem crossing_cell_caps (z : X → I → Site e f l) (hp : Source p 0)
    (sub : R ⊆ P ∨ R ⊆ Q) :
    BundleCaps p (crossing (cellChecks p z) P Q) R z := by
  rcases sub with h|h
  · exact cell_caps z hp h fun _ hi => (mem_filter.mp hi).2.1
  exact cell_caps z hp h fun _ hi => (mem_filter.mp hi).2.2

end PolylogExtractors.Mosaic

end

/-! ## Bounding a product of local tests by its nontrivial parity estimates -/

section

namespace PolylogExtractors.Amplify

open Classical Finset

variable {ι X : Type} [Fintype X] {h : ℕ} {δ γ C : ℝ} {p : X → ℝ}

-- Separate the zero frequency. At all other frequencies use only |hat f| ≤ 1.
private theorem one_word {f : Word h → ℝ} (hf : Weight f) (w : X → Word h)
    (hd : 0 ≤ δ) (cost : δ * 2^h ≤ γ) (hc : 0 ≤ C)
    (h₀ : |∑ x, p x| ≤ C)
    (h₁ : ∀ r, r ≠ 0 → |∑ x, p x * phase r (w x)| ≤ C * δ) :
    |∑ x, p x * f (w x)| ≤ (|avg f| + γ) * C := by
  let g (r : Word h) := Thick.hat f r * ∑ x, p x * phase r (w x)
  have e : (∑ x, p x * f (w x)) = ∑ r, g r := by
    simp_rw [Thick.inversion f, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    unfold g
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have b (r : Word h) :
      |g r| ≤ (if r = 0 then |avg f| * C else 0) + C * δ := by
    unfold g
    rw [abs_mul]
    by_cases hr : r = 0
    · subst r
      have z (y : Word h) : phase 0 y = 1 := by simp [phase, sign]
      simp only [Thick.hat, z, mul_one, ↓reduceIte]
      exact (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _)).trans
        (le_add_of_nonneg_right (mul_nonneg hc hd))
    rw [ite_eq_right hr, zero_add]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Thick.hat_abs hf r)).trans (h₁ r hr)
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun r _ => b r).trans ?_)
  rw [sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _), sum_const, card_univ,
    nsmul_eq_mul, TV.card_real, add_mul]
  apply add_le_add le_rfl
  simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_right cost hc

variable {w : ι → X → Word h} {A : Finset ι}

-- Empty support is included here so that induction works for signed weights.
private def controlled (p : X → ℝ) (w : ι → X → Word h) (A : Finset ι) (C δ : ℝ) : Prop :=
  ∀ U ⊆ A, ∀ r : ι → Word h, (∀ i ∈ U, r i ≠ 0) →
    |∑ x, p x * ∏ i ∈ U, phase (r i) (w i x)| ≤ C * δ ^ U.card

private theorem controlled.twist [DecidableEq ι] {i : ι} (hi : i ∉ A)
    (hb : controlled p w (insert i A) C δ) {s : Word h} (hs : s ≠ 0) :
    controlled (fun x => p x * phase s (w i x)) w A (C * δ) δ := by
  intro U hu r hr
  have fresh : i ∉ U := fun h => hi (hu h)
  let v (j : ι) := if j = i then s else r j
  have eq (j : ι) (hj : j ∈ U) : v j = r j :=
    ite_eq_right (show j ≠ i from fun e => fresh (e ▸ hj))
  have nonzero : ∀ j ∈ insert i U, v j ≠ 0 := by
    intro j hj
    rcases mem_insert.mp hj with rfl | h
    · simpa [v] using hs
    rw [eq j h]
    exact hr j h
  have b := hb (insert i U) (insert_subset_insert i hu) v nonzero
  have e (x : X) : p x * (∏ j ∈ insert i U, phase (v j) (w j x)) =
      p x * phase s (w i x) * ∏ j ∈ U, phase (r j) (w j x) := by
    rw [prod_insert fresh, show v i = s from ite_eq_left rfl, ← mul_assoc]
    exact congrArg (_ * ·) (prod_congr rfl fun j hj => by rw [eq j hj])
  simp only [e, card_insert_of_notMem fresh, pow_succ', ← mul_assoc] at b
  exact b

-- The product bound requires no independence assumption on the words.
private theorem controlled.product (hb : controlled p w A C δ)
    (f : ι → Word h → ℝ) (hf : ∀ i, Weight (f i))
    (hd : 0 ≤ δ) (cost : δ * 2^h ≤ γ) (hc : 0 ≤ C) :
    |∑ x, p x * ∏ i ∈ A, f i (w i x)| ≤ (∏ i ∈ A, (|avg (f i)| + γ)) * C := by
  have hg := (mul_nonneg hd (by positivity : (0 : ℝ) ≤ 2^h)).trans cost
  induction A using Finset.induction_on generalizing p C with
  | empty => simpa using hb ∅ (empty_subset _) 0 (by simp)
  | @insert i A hi ih =>
    let q (x : X) := p x * ∏ j ∈ A, f j (w j x)
    have e (x : X) : p x * (∏ j ∈ insert i A, f j (w j x)) = q x * f i (w i x) := by
      rw [prod_insert hi]
      unfold q
      ac_rfl
    have rest : controlled p w A C δ :=
      fun U hU => hb U (hU.trans (subset_insert _ _))
    simp only [e]
    rw [prod_insert hi, mul_assoc]
    refine one_word (hf i) (w i) hd cost (by positivity) (ih rest hc) ?_
    intro r hr
    have key := ih (hb.twist hi hr) (mul_nonneg hc hd)
    rw [mul_assoc]
    exact le_trans (le_of_eq (congrArg abs (sum_congr rfl
      fun x _ => mul_right_comm (p x) _ (phase r (w i x))))) key

/-- A product of one bounded test per site. A nonzero frequency costs γ at each site. -/
theorem parity_product_bound (f : ι → Word h → ℝ) (hf : ∀ i, Weight (f i))
    (hd : 0 ≤ δ) (cost : δ * 2^h ≤ γ) (mass : |∑ x, p x| ≤ 1)
    (bias : ∀ U ⊆ A, U.Nonempty → ∀ r : ι → Word h, (∀ i ∈ U, r i ≠ 0) →
      |∑ x, p x * ∏ i ∈ U, phase (r i) (w i x)| ≤ δ ^ U.card) :
    |∑ x, p x * ∏ i ∈ A, f i (w i x)| ≤ ∏ i ∈ A, (|avg (f i)| + γ) := by
  have hb : controlled p w A 1 δ := by
    intro U hu r hr
    rcases U.eq_empty_or_nonempty with rfl | ne
    · simpa using mass
    rw [one_mul]
    exact bias U hu ne r hr
  simpa only [mul_one] using hb.product f hf hd cost zero_le_one

end PolylogExtractors.Amplify

end
