module

public import PEExactGridSites

public section
noncomputable section

/-! # Character bounds on a pair of passing paths -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic

local notation "𝔽" => ZMod 2

/-- The fixed field operations and indices, independent of the source laws. -/
structure Mixer (I J B K : Type) [Field K] [Algebra 𝔽 K] (e f l d : ℕ) where
  /-- Word multiplication used for each data pair and the final coefficient. -/
  mul : Word f → Word f → Word f
  /-- Multiplier determined by the slot tag and the site's address. -/
  coeff : Word (e/2) → Word e → Word f
  /-- Distinct `e/2`-bit tags for every cell and panel slot. -/
  tag : Slot I J B ↪ Word (e/2)
  /-- Field weights of the panel entries for each output column. -/
  A : J → B → K
  /-- Binary coordinates encoding each mixed field element as `d` bits. -/
  enc : K ≃ₗ[𝔽] Word d
  /-- Binary-linear map sending tagged products into the mixing field. -/
  π : Word f →ₗ[𝔽] K

variable {I J B K X Y : Type} [Field K] [Algebra 𝔽 K] [Fintype J] [Fintype B]
  {e f l d m : ℕ}

/-- Evaluate the tagged words and apply the matrix to the bundle coordinates. -/
@[expose] def Mixer.eval (M : Mixer I J B K e f l d)
    (x : Slot I J B → Site e f l) : I → Row J d :=
  grid M.A M.enc M.π (fun v => taggedProduct M.mul M.coeff (M.tag v) (x v))

variable [Fintype I]

/-- Tag correlation, surjectivity, spreading and size hypotheses for testing sparse row
characters. -/
structure Mixer.Good (M : Mixer I J B K e f l d) (m : ℕ) : Prop where
  corr : TagCorrelation l M.mul M.coeff
  onto : Function.Surjective M.π
  spreads : Spreads M.A m
  size : 100*(m:ℝ) ≤ tagSlack * Fintype.card B
  nonempty : 1 ≤ Fintype.card B
  room : Fintype.card (Slot I J B) + 1 ≤ 2^(e/2)
  width : e ≤ 2*f*l

variable [DecidableEq I] [Fintype X] [Fintype Y] [Fintype K] {p : X → ℝ} {q : Y → ℝ}
  {S : Finset X} {T : Finset Y} {P Q U : Finset I} {M : Mixer I J B K e f l d}

theorem Mixer.Good.box (good : M.Good m) (hp : Source p 0) (hq : Source q 0)
    (a : X → Slot I J B → Site e f l) (b : Y → Slot I J B → Site e f l)
    (caps : ∀ R : Finset I, R ⊆ P ∨ R ⊆ Q →
      BundleCaps p S (bundles J B R) a ∧ BundleCaps q T (bundles J B R) b)
    (hu : U ⊆ P ∪ Q) (hne : U.Nonempty) (r : I → Row J d)
    (hr : ∀ i ∈ U, r i ≠ 0 ∧ (active (r i)).card ≤ m) :
    |onBox p q (S,T) (fun x y =>
      ∏ i ∈ U, character (r i) (M.eval (a x + b y) i))| ≤
      rowError (Fintype.card B) e ^ U.card := by
  obtain ⟨L,β,lo,nonzero,eq⟩ := many good.spreads M.enc good.onto r hr
  let H := slots U (fun i => active (r i)) L
  let g := (H.card+1)/2
  obtain ⟨bound,R,V,path,sub,hv,bundle,hk,frac⟩ :=
    controlled hu good.size lo (fun i hi => (hr i hi).2)
  have hg : 1 ≤ g := by
    have pos := Nat.mul_pos (card_pos.mpr hne) good.nonempty
    change U.card * Fintype.card B ≤ 3*g at bound
    omega
  have room : 2*g ≤ 2^(e/2) := by
    have x := card_le_univ H
    have y := good.room
    unfold g
    omega
  obtain ⟨ha,hb⟩ := caps R path
  have main := sites good.corr hg rfl room sub hv bundle hk good.width frac
    M.tag β nonzero a b hp hq ha hb
  refine le_trans (le_of_eq (congrArg abs (congrArg (onBox p q (S,T)) ?_)))
    (main.trans (tag_to_rows bound))
  funext x y
  exact eq (fun v => taggedProduct M.mul M.coeff (M.tag v) (a x v + b y v))

end PolylogExtractors.Mosaic

end

/-! ## Centering the row test at its uniform mean -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic

variable {X J : Type} [Fintype X] [Fintype J] [DecidableEq J]
    {d t : ℕ} {B C δ : ℝ} {F : Row J d → ℝ}

/-- The centered functional vanishes at the trivial character even
when p is signed and has arbitrary total mass. -/
private def centered (p : X → ℝ) (w : X → Row J d) : (Row J d → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ x, p x * f (w x)) - (∑ x, p x) * avg f
  map_add' f g := by
    simp only [Pi.add_apply, mul_add, sum_add_distrib, show avg
      (f+g) = avg f + avg g from Avg.add f g]
    ring
  map_smul' r f := by
    change (∑ x, p x * (r * f (w x))) - (∑ x, p x) * avg (fun z => r * f z) =
      r * ((∑ x, p x * f (w x)) - (∑ x, p x) * avg f)
    rw [Avg.cmul, mul_sub, mul_left_comm _ r (avg f), mul_sum]
    exact congrArg (· - r * ((∑ x, p x) * avg f))
      (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem single_row (p : X → ℝ) (w : X → Row J d) (hf : Spectrum F t B)
    (hc : 0 ≤ C) (hd : 0 ≤ δ) (mass : |∑ x, p x| ≤ C)
    (test : ∀ r, r ≠ 0 → (active r).card ≤ t →
      |∑ x, p x * character r (w x)| ≤ C*δ) :
    |∑ x, p x * F (w x)| ≤ (|avg F| + B*δ)*C := by
  have h : |centered p w F| ≤ B*(C*δ) := by
    refine hf.2 _ _ (mul_nonneg hc hd) fun r hr => ?_
    change |(∑ x, p x * character r (w x)) - (∑ x, p x)*avg (character r)| ≤ _
    by_cases hz : r = 0
    · subst r
      rw [show character (0 : Row J d) = (fun _ => 1) from funext character_zero,
        Avg.const]
      simp only [mul_one, sub_self, abs_zero]
      exact mul_nonneg hc hd
    rw [character_mean hz, mul_zero, sub_zero]
    exact test r hz hr
  have hm : |(∑ x, p x)*avg F| ≤ |avg F| * C := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left mass (abs_nonneg _)
  change |(∑ x, p x * F (w x)) - (∑ x, p x)*avg F| ≤ _ at h
  rw [add_mul, mul_assoc B, mul_comm δ C, add_comm]
  have triangle := (abs_add_le _ _).trans (add_le_add h hm)
  rwa [sub_add_cancel] at triangle

end PolylogExtractors.Mosaic

end

/-! ## Budget rules for sums and products of row functions -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic

variable {J : Type} [Fintype J] {d s t : ℕ} {B D : ℝ} {F G : Row J d → ℝ}

private def twist (L : (Row J d → ℝ) →ₗ[ℝ] ℝ) (f : Row J d → ℝ) :
    (Row J d → ℝ) →ₗ[ℝ] ℝ where
  toFun g := L (f*g)
  map_add' a b := by rw [mul_add, map_add]
  map_smul' r g := by rw [mul_smul_comm, map_smul]; rfl

/-- Products add the possible numbers of active columns. -/
theorem Spectrum.mul (hf : Spectrum F t B) (hg : Spectrum G s D) :
    Spectrum (fun w => F w * G w) (t+s) (B*D) := by
  refine ⟨mul_nonneg hf.1 hg.1, fun L C hc h => ?_⟩
  change |twist L F G| ≤ _
  rw [mul_comm B D, mul_assoc]
  refine hg.2 (twist L F) (B*C) (mul_nonneg hf.1 hc) fun r hr => ?_
  change |L (F * character r)| ≤ _
  rw [mul_comm]
  refine hf.2 (twist L (character r)) C hc fun z hz => ?_
  change |L (character r * character z)| ≤ _
  rw [← character_add]
  exact h _ ((active_add _ _).trans ((Nat.add_le_add hr hz).trans_eq (Nat.add_comm s t)))

theorem Spectrum.sum {I : Type} (S : Finset I) {f : I → Row J d → ℝ}
    (hf : ∀ i ∈ S, Spectrum (f i) t B) (hb : 0 ≤ B) :
    Spectrum (fun w => ∑ i ∈ S, f i w) t (S.card*B) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hb, fun L C hc h => ?_⟩
  rw [show (fun w => ∑ i ∈ S, f i w) = ∑ i ∈ S, f i by
    funext w; exact (Finset.sum_apply w S f).symm, map_sum]
  refine (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum fun i hi => (hf i hi).2 L C hc h).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_assoc]

theorem Spectrum.product {I : Type} (S : Finset I) {f : I → Row J d → ℝ}
    (hf : ∀ i, Spectrum (f i) t B) :
    Spectrum (fun w => ∏ i ∈ S, f i w) (S.card*t) (B^S.card) := by
  induction S using Finset.induction_on with
  | empty => simpa using (Spectrum.one (J := J) (d := d))
  | @insert i S hi ih =>
    simp only [prod_insert hi, card_insert_of_notMem hi, Nat.succ_mul, pow_succ]
    rw [add_comm, mul_comm (B^S.card)]
    exact (hf i).mul ih

end PolylogExtractors.Mosaic

end

/-! ## Joint histories and the two tests at a site -/

section

namespace PolylogExtractors.Amplify

open Classical Finset Boxes

variable {X ι A D C : Type} {a : ι → X → A} {d : ι → X → D}
  {S : Finset ι} {x y : X}

/-- Each disclosed site records both labels on this side of the rectangle. -/
@[expose] def history (a : ι → X → A) (d : ι → X → D) (S : Finset ι) (x : X) :
    S → A × D := fun i => (a i x, d i x)

theorem history_eq_iff :
    history a d S x = history a d S y ↔
      ∀ i ∈ S, a i x = a i y ∧ d i x = d i y := by
  constructor
  · intro h i hi
    exact Prod.mk.inj (congrFun h ⟨i, hi⟩)
  · intro h
    funext i
    exact Prod.ext (h i i.property).1 (h i i.property).2

/-- The observed value of one label costs at most a fraction c of the history mass. -/
@[expose] def labelCap (p : X → ℝ) (s : Finset X) (f : X → C) (c : ℝ) (x : X) : Prop :=
  wt p (s.filter fun y => f y = f x) ≤ wt p s * c

variable [Fintype X] {p : X → ℝ} {ca cd : ℝ}

/-- Test each label separately, given the same joint history. -/
@[expose] def markTest (p : X → ℝ) (a : ι → X → A) (d : ι → X → D) (ca cd : ℝ)
    (x : X) (S : Finset ι) (i : ι) : Prop :=
  let s := univ.filter fun y => history a d S y = history a d S x
  labelCap p s (a i) ca x ∧ labelCap p s (d i) cd x

/-- The corresponding marginal tests under a residual law. -/
@[expose] def marginalTest (q : X → ℝ) (a : ι → X → A) (d : ι → X → D) (ca cd : ℝ)
    (x : X) (i : ι) : Prop :=
  marginalLaw q (a i) (a i x) ≤ ca ∧ marginalLaw q (d i) (d i x) ≤ cd

private theorem labelCap_iff {s : Finset X} (hs : 0 < wt p s) (f : X → C) (c : ℝ) :
    labelCap p s f c x ↔ marginalLaw (Boxes.cond p s) f (f x) ≤ c := by
  unfold labelCap marginalLaw
  rw [restrict_test, div_le_iff₀ hs, mul_comm c]

/-- Normalization gives the marginal tests exactly on a positive history. -/
theorem markTest_iff_marginalTest {u : S → A × D} (hx : history a d S x = u)
    (hs : 0 < wt p (univ.filter fun y => history a d S y = u)) (i : ι) :
    markTest p a d ca cd x S i ↔
      marginalTest (Boxes.cond p (univ.filter fun y => history a d S y = u)) a d ca cd x i := by
  subst u
  exact and_congr (labelCap_iff hs (a i) ca) (labelCap_iff hs (d i) cd)

end PolylogExtractors.Amplify

end

/-! ## Conditioning on a fixed history of labels -/

section

namespace PolylogExtractors.Amplify

open Classical Finset Boxes

variable {X ι A D : Type} [Fintype X] [Fintype ι]
  {a : ι → X → A} {d : ι → X → D} {p : X → ℝ} {ca cd τ : ℝ} {B k : ℕ}

/-- Number of sites at which a test fails. -/
@[expose] def failures (P : ι → Prop) : ℕ :=
  (univ.filter fun i => ¬ P i).card

/-- A bound on exceptional samples under any law of sufficiently high entropy. -/
@[expose] def marginalException (a : ι → X → A) (d : ι → X → D)
    (ca cd : ℝ) (B l : ℕ) (τ : ℝ) : Prop :=
  ∀ q : X → ℝ, Source q l →
    wt q (univ.filter fun x => B < failures (marginalTest q a d ca cd x)) ≤ τ

theorem marginalException.nonneg (hp : Source p k)
    (tail : marginalException a d ca cd B (k / 2) τ) : 0 ≤ τ := by
  apply (nn hp.1 _).trans (tail p ?_)
  refine ⟨hp.1, hp.2.1, fun x => (hp.2.2 x).trans ?_⟩
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))

-- A light fiber costs its whole mass. A heavy one has enough remaining entropy.
private theorem history_piece (hp : Source p k)
    (tail : marginalException a d ca cd B (k / 2) τ)
    (S : Finset ι) (u : S → A × D) :
    let s := univ.filter fun x => history a d S x = u
    wt p (s.filter fun x => B < failures (markTest p a d ca cd x S)) ≤
      wt p s * τ + 1 / (2 : ℝ) ^ (k / 2) := by
  intro s
  by_cases h : 1 / (2 : ℝ) ^ (k / 2) ≤ wt p s
  · have pos : 0 < wt p s := lt_of_lt_of_le (by positivity) h
    let q := Boxes.cond p s
    have hq : Source q (k / 2) := Folded.input_source hp h (by omega)
    have ht := tail q hq
    let P := fun x => B < failures (marginalTest q a d ca cd x)
    change wt (Boxes.cond p s) (univ.filter P) ≤ τ at ht
    rw [wt, sum_filter, restrict_test, div_le_iff₀ pos, mul_comm τ] at ht
    refine (up hp.1 ?_).trans (ht.trans (le_add_of_nonneg_right (by positivity)))
    intro x hx
    obtain ⟨hs, hb⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hs, ?_⟩
    have eq : markTest p a d ca cd x S = marginalTest q a d ca cd x := by
      funext i
      exact propext (markTest_iff_marginalTest (mem_filter.mp hs).2 pos i)
    rw [eq] at hb
    exact hb
  · exact (up hp.1 (filter_subset _ _)).trans
      ((le_of_not_ge h).trans (le_add_of_nonneg_left
        (mul_nonneg (nn hp.1 _) (tail.nonneg hp))))

variable [Fintype A] [Fintype D]

/-- Sum over the joint label histories at one prescribed set of sites. -/
theorem marked_history_mass (hp : Source p k)
    (tail : marginalException a d ca cd B (k / 2) τ) (S : Finset ι) :
    wt p (univ.filter fun x => B < failures (markTest p a d ca cd x S)) ≤
      τ + (Fintype.card A * Fintype.card D : ℝ) ^ S.card / 2 ^ (k / 2) := by
  let H := history a d S
  let s := fun u => univ.filter fun x => H x = u
  let P := fun x => B < failures (markTest p a d ca cd x S)
  have total : ∑ u, wt p (s u) = 1 := (sum_fiberwise univ H p).trans hp.2.1
  change wt p (univ.filter P) ≤ _
  rw [wt, sum_filter, ← sum_fiberwise univ H]
  refine le_trans (b := ∑ u, (wt p (s u) * τ + 1 / (2 : ℝ) ^ (k / 2))) ?_ ?_
  · refine sum_le_sum fun u _ => ?_
    rw [← sum_filter]
    exact history_piece hp tail S u
  · rw [sum_add_distrib, ← sum_mul, total, one_mul, sum_const, card_univ,
      Fintype.card_fun, Fintype.card_coe, Fintype.card_prod, nsmul_eq_mul,
      Nat.cast_pow, Nat.cast_mul, ← mul_div_assoc, mul_one]

end PolylogExtractors.Amplify

end
