module

public import PEStaggerPrior

public section
noncomputable section

open PolylogExtractors.Compression renaming ind → flag

/-! # Prefix and suffix entropy, conditional on a random cutoff -/

section

namespace PolylogExtractors.Stagger.Info
open ApproximateDuality Finset
open Classical
variable {Ω α β ι : Type} [Fintype Ω] (p : Law Ω)
  [LinearOrder ι] [Fintype ι]

variable [Inhabited α]

/-- Hide positions outside the chosen prefix. -/
@[expose] def visible (D : Ω → ι → Prop) (X : Ω → ι → α) (x : Ω) (i : ι) :=
  if D x i then X x i else default

omit [Fintype Ω] [LinearOrder ι] [Fintype ι] in
theorem visible_eq {D : Ω → ι → Prop} (X : Ω → ι → α) {x y : Ω} (h : D x = D y) :
    visible D X x = visible D X y ↔ ∀ i, D x i → X x i = X y i := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  by_cases e : D x i <;> simp [visible, ← h, e]

theorem prefix_info (X : Ω → ι → α) (W : Ω → β) {D : Ω → ι → Prop}
    (h : Gives W D) (hd : ∀ x i j, j < i → D x i → D x j)
    (i : ι) {x : Ω} (hx : 0 < p.mass x) :
    info p (visible D X) W i x = flag (D x i) * info p X W i x := by
  by_cases e : D x i
  · rw [flag, ite_eq_left e, one_mul]
    unfold info surprise
    congr 2
    apply prob_local
    · intro y
      rw [prior_eq, prior_eq]
      by_cases q : W x = W y
      · have t (k : ι) (hk : k < i) :
            visible D X x k = visible D X y k ↔ X x k = X y k := by
          simp only [visible, ← h q, ite_eq_left (hd x i k hk e)]
        exact and_congr (forall_congr' fun k => forall_congr' fun hk => t k hk) Iff.rfl
      · simp [q]
    · intro y v
      have q := ((prior_eq _ _ _ _ _).mp v).2
      simp only [visible, ← h q, ite_eq_left e]
  · rw [flag, ite_eq_right e, zero_mul]
    exact surprise_fixed p hx fun y v => by
      have q := ((prior_eq _ _ _ _ _).mp v).2
      simp only [visible, ← h q, ite_eq_right e]

theorem prefix_entropy (X : Ω → ι → α) (W : Ω → β) {D : Ω → ι → Prop}
    (h : Gives W D) (hd : ∀ x i j, j < i → D x i → D x j) :
    givenH p (visible D X) W = ∑ i, mean p (fun x => flag (D x i) * info p X W i x) := by
  rw [← info_sum]
  exact sum_congr rfl fun i _ => mean_congr fun _ hx => prefix_info p X W h hd i hx

theorem suffix_entropy (X : Ω → ι → α) (W : Ω → β) {D : Ω → ι → Prop}
    (h : Gives W D) (hd : ∀ x i j, j < i → D x i → D x j) :
    givenH p X (join (visible D X) W) =
      ∑ i, mean p (fun x => flag (¬ D x i) * info p X W i x) := by
  have e : givenH p (join X (visible D X)) W = givenH p X W := by
    refine cond_same p fun x y v => ?_
    rw [join_eq, visible_eq X (h v)]
    exact and_iff_left_of_imp fun t i _ => congrFun t i
  rw [cond_add, prefix_entropy p X W h hd, ← info_sum p X W] at e
  rw [eq_sub_iff_add_eq.mpr e, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mean_sub]
  refine mean_congr fun x _ => ?_
  by_cases b : D x i <;> simp [flag, b]

end PolylogExtractors.Stagger.Info

end

/-! ## Entropy budget for visible and hidden letters -/

section

namespace PolylogExtractors.Stagger.Info
open ApproximateDuality Finset
open Classical

variable {Ω ι α β : Type} [Fintype Ω] [LinearOrder ι] [Fintype ι]
  (p : Law Ω) (X : Ω → ι → α) (W : Ω → β) [Inhabited α]

/-- An index known from the record can be substituted into the individual
letter surprises, even after conditioning on the whole visible prefix. -/
theorem index_entropy {u : Ω → ι} (hu : Gives W u) :
    givenH p (fun x => X x (u x)) (join (visible (fun x i => i < u x) X) W) =
      mean p (fun x => info p X W (u x) x) := by
  rw [← mean_surprise]
  refine mean_congr fun x _ => ?_
  unfold info surprise
  congr 2
  apply prob_local
  · intro y
    rw [join_eq, prior_eq]
    by_cases h : W x = W y
    · rw [visible_eq X (show (fun i => i < u x) = (fun i => i < u y) by rw [hu h])]
    · simp [h]
  · intro y v
    rw [hu ((join_eq _ _ _ _).mp v).2]

variable [Fintype α] {g : ℕ}

/-- A known choice of positions costs at most g bits per visible letter. -/
theorem visible_capacity (hg : Fintype.card α = 2^g) {D : Ω → ι → Prop} (h : Gives W D)
    (hd : ∀ x i j, j < i → D x i → D x j) :
    givenH p (visible D X) W ≤ ∑ i, mean p (fun x => flag (D x i) * g) := by
  rw [prefix_entropy p X W h hd]
  refine sum_le_sum fun i _ => ?_
  let w := fun x => flag (D x i)
  have hw : Gives (prior X W i) w := by
    intro x y e
    have q := ((prior_eq _ _ _ _ _).mp e).2
    simp only [w, h q]
  have h0 := flat_bound p (fun x => X x i) (prior X W i) hg hw (fun _ => flag_nonneg _)
  have hn : 0 ≤ mean p (fun x => w x * flatCharge p (fun y => X y i) (prior X W i) g x) :=
    sum_nonneg fun x _ => mul_nonneg (p.nonneg x) (mul_nonneg (flag_nonneg _) (penalty_nonneg _))
  have b := hn.trans h0
  simp only [mul_sub, mean_sub] at b
  exact sub_nonneg.mp b

/-- The combined charge on the unused suffix is bounded by g times
the expected suffix length minus its conditional entropy. -/
theorem suffix_capacity (hg : Fintype.card α = 2^g) {D : Ω → ι → Prop} (h : Gives W D)
    (hd : ∀ x i j, j < i → D x i → D x j) :
    (∑ i, mean p (fun x => flag (¬ D x i) *
      flatCharge p (fun y => X y i) (prior X W i) g x)) ≤
      Fintype.card ι * (g:ℝ) - givenH p X (join (visible D X) W) -
        ∑ i, mean p (fun x => flag (D x i) * g) := by
  rw [suffix_entropy p X W h hd, ← show (∑ _ : ι, (g:ℝ)) = Fintype.card ι * (g:ℝ) by
    rw [sum_const, card_univ, nsmul_eq_mul], ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  let w := fun x => flag (¬ D x i)
  have hw : Gives (prior X W i) w := by
    intro x y e
    have q := ((prior_eq _ _ _ _ _).mp e).2
    simp only [w, h q]
  refine (flat_bound p (fun x => X x i) (prior X W i) hg hw (fun _ => flag_nonneg _)).trans_eq ?_
  rw [← mean_const p (g:ℝ), ← mean_sub, ← mean_sub]
  refine mean_congr fun x _ => ?_
  by_cases b : D x i <;> simp [w, flag, b, info, mean_const]

end PolylogExtractors.Stagger.Info

end

/-! ## Reconstructing unused row suffixes in reverse row order -/

section

namespace PolylogExtractors.Stagger.Info
open ApproximateDuality Finset
open Classical

variable {Ω ι κ α β γ : Type} {R : Type}
  [LinearOrder ι] [Fintype ι]

/-- The current row is absent. Later rows are complete and earlier rows
are supplied in their visible form. -/
@[expose] def backdrop [Inhabited R] (X Y : Ω → ι → R) (i : ι) (x : Ω) (j : ι) :=
  if j = i then default else if i < j then X x j else Y x j

omit [Fintype ι] in
theorem backdrop_eq [Inhabited R] (X Y : Ω → ι → R) (i : ι) (x y : Ω) :
    backdrop X Y i x = backdrop X Y i y ↔
      (∀ j < i, Y x j = Y y j) ∧ (∀ j, i < j → X x j = X y j) := by
  constructor
  · intro h
    constructor
    · intro j hj
      simpa [backdrop, hj.ne, not_lt_of_ge hj.le] using congrFun h j
    · intro j hj
      simpa [backdrop, hj.ne', hj] using congrFun h j
  · rintro ⟨hb,ha⟩
    funext j
    rcases lt_trichotomy j i with h|h|h
    · simp [backdrop, h.ne, not_lt_of_ge h.le, hb _ h]
    · simp [backdrop, h]
    · simp [backdrop, h.ne', h, ha _ h]

variable [Fintype Ω] (p : Law Ω)

theorem rows_identity [Inhabited R] (X Y : Ω → ι → R) (W : Ω → β)
    (h : ∀ x y, W x = W y → ∀ i, X x i = X y i → Y x i = Y y i) :
    givenH p X W = givenH p Y W +
      ∑ i, givenH p (fun x => X x i) (join (fun x => Y x i) (join (backdrop X Y i) W)) := by
  have he : givenH p (join X Y) W = givenH p X W := by
    refine cond_same p fun x y hw => ?_
    rw [join_eq]
    exact and_iff_left_of_imp fun e => funext fun i => h x y hw i (congrFun e i)
  rw [← he, cond_add, add_comm, ← cond_all p X (join Y W), chain_rev]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => cond_record p _ fun x y => ?_)
  simp only [join_eq, select_eq, mem_filter, mem_univ, true_and, backdrop_eq]
  constructor
  · rintro ⟨ha,hy,hw⟩
    exact ⟨congrFun hy _,⟨fun _ _ => congrFun hy _,ha⟩,hw⟩
  · rintro ⟨hi,⟨hb,ha⟩,hw⟩
    refine ⟨ha,funext fun j => ?_,hw⟩
    rcases lt_trichotomy j i with hji|hji|hji
    · exact hb j hji
    · exact hji.symm ▸ hi
    · exact h x y hw j (ha j hji)

variable [LinearOrder κ] [Fintype κ] [Inhabited α]
  (X : Ω → ι → κ → α) (D : Ω → ι → κ → Prop)

/-- The prefix supplied in every row. -/
@[expose] def prefixes (x : Ω) (i : ι) := visible (fun y => D y i) (fun y => X y i) x

/-- Context for an entire row before the left to right predictions start. -/
@[expose] def context (W : Ω → β) (i : ι) := join (backdrop X (prefixes X D) i) W

variable {D} {W : Ω → β}

omit [Fintype Ω] [Fintype ι] [LinearOrder κ] [Fintype κ] in
theorem context_knows (h : Gives W D) (i : ι) :
    Gives (context X D W i) (fun x => D x i) :=
  fun _ _ e => congrFun (h (congrArg Prod.snd e)) i

omit [LinearOrder κ] [Fintype κ] in
theorem rows_entropy (h : Gives W D) :
    givenH p X W = givenH p (prefixes X D) W +
      ∑ i, givenH p (fun x => X x i)
        (join (fun x => prefixes X D x i) (context X D W i)) := by
  apply rows_identity
  intro x y hw i e
  funext j
  simp only [prefixes, visible, h hw, e]

/-- The entire surplus in the visible rows is charged only once. -/
theorem visible_rows_bound [Fintype α] {g : ℕ} (hg : Fintype.card α = 2^g)
    (h : Gives W D) (hd : ∀ x i j k, k < j → D x i j → D x i k) :
    givenH p (prefixes X D) W ≤
      ∑ i, ∑ j, mean p (fun x => flag (D x i j) * g) := by
  rw [← cond_all, chain]
  refine sum_le_sum fun i _ => ?_
  exact (cond_join_le p _ _ _).trans
    (visible_capacity p (fun x => X x i) W hg (D := fun x => D x i)
      (fun _ _ e => congrFun (h e) i) (fun x => hd x i))

end PolylogExtractors.Stagger.Info

end

/-! ## Two global prediction budgets on the unused suffixes -/

section

namespace PolylogExtractors.Stagger.Info
open ApproximateDuality Finset
open Classical

variable {Ω ι κ α β γ : Type}
  [Fintype Ω] [Fintype α] [LinearOrder κ] [Fintype κ]
  (p : Law Ω)

/-- Charge for suppressing the extra record V on one row. -/
@[expose] def rowCharge (X : Ω → κ → α) (V : Ω → β) (W : Ω → γ) (j : κ) :=
  charge p (fun x => X x j) (prior X V j) (prior X W j)

omit [Fintype Ω] [Fintype α] in
theorem prior_gives (X : Ω → κ → α) {V : Ω → β} {W : Ω → γ}
    (h : Gives V W) (j : κ) : Gives (prior X V j) (prior X W j) :=
  fun x y e => (prior_eq X W j x y).mpr
    ⟨((prior_eq X V j x y).mp e).1, h ((prior_eq X V j x y).mp e).2⟩

theorem charge_row (X : Ω → κ → α) {V : Ω → β} {W : Ω → γ} (h : Gives V W) :
    ∑ j, mean p (rowCharge p X V W j) ≤ givenH p X W - givenH p X V := by
  rw [← info_sum, ← info_sum p X V, ← sum_sub_distrib]
  simp only [info, mean_surprise]
  exact sum_le_sum fun j _ => charge_information p (fun x => X x j)
    (prior X V j) (prior X W j) (prior_gives X h j)

variable [Inhabited α]

theorem charge_suffix (X : Ω → κ → α) {V : Ω → β} {W : Ω → γ} {D : Ω → κ → Prop}
    (h : Gives V W) (hm : Gives W D) (hd : ∀ x j k, k < j → D x j → D x k) :
    ∑ j, mean p (fun x => flag (¬ D x j) * rowCharge p X V W j x) ≤
      givenH p X (join (visible D X) W) - givenH p X (join (visible D X) V) := by
  rw [suffix_entropy p X W hm hd, suffix_entropy p X V (h.trans hm) hd, ← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← mean_sub]
  have hm' : Gives (prior X V j) (fun x => flag (¬ D x j)) := by
    intro x y e
    have he := hm (h (congrArg Prod.snd e))
    simp only [he]
  refine (charge_bound p (fun x => X x j) (prior X V j) (prior X W j)
    (prior_gives X h j) hm' (fun _ => flag_nonneg _)).trans_eq ?_
  exact mean_congr fun _ _ => mul_sub _ _ _

variable [Fintype ι] [LinearOrder ι] (X : Ω → ι → κ → α)
  {D : Ω → ι → κ → Prop} {W : Ω → β} {V : Ω → γ}

/-- Adding the hidden record costs at most the information it carries
about the whole array. This remains true on the selected suffixes. -/
theorem suffix_information (h : Gives V W) (hm : Gives W D)
    (hd : ∀ x i j k, k < j → D x i j → D x i k) :
    (∑ i, ∑ j, mean p (fun x => flag (¬ D x i j) *
      rowCharge p (fun y => X y i) (context X D V i) (context X D W i) j x)) ≤
      givenH p X W - givenH p X V := by
  rw [rows_entropy p X hm, rows_entropy p X (h.trans hm), add_sub_add_comm]
  refine le_add_of_nonneg_of_le (sub_nonneg.mpr (cond_decreases p _ h)) ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  have he : Gives (context X D V i) (context X D W i) := by
    intro x y e
    simp only [context, join_eq] at e ⊢
    exact ⟨e.1, h e.2⟩
  exact charge_suffix p (fun y => X y i) he
    (context_knows X hm i) (fun x => hd x i)

/-- Total charge of the uniform predictor on all unused suffixes. -/
theorem suffix_uniform {g : ℕ} (hg : Fintype.card α = 2^g)
    (h : Gives W D) (hd : ∀ x i j k, k < j → D x i j → D x i k) :
    (∑ i, ∑ j, mean p (fun x => flag (¬ D x i j) *
      flatCharge p (fun y => X y i j) (prior (fun y => X y i) (context X D W i) j) g x)) ≤
      (Fintype.card ι:ℝ) * (Fintype.card κ * (g:ℝ)) - givenH p X W := by
  have he := sum_le_sum (s := univ) (fun i _ =>
    suffix_capacity p (fun y => X y i) (context X D W i) hg
      (context_knows X h i) (fun x => hd x i))
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at he
  refine he.trans ?_
  rw [rows_entropy p X h, sub_add_eq_sub_sub, sub_right_comm]
  exact sub_le_sub (sub_le_sub_left (visible_rows_bound p X hg h hd) _) le_rfl

end PolylogExtractors.Stagger.Info

end

/-! ## The records used by each of the four predictors -/

section

namespace PolylogExtractors.Stagger.Draw

open Info
open Classical

variable {Ω : Type} {r l M d : ℕ} (a : Draw Ω r l M d)
  (s : Finset (Fin r)) (t : Fin M)

/-- Coarse offsets disclosed for the retained rows only. -/
@[expose] def kept := select s a.high

/-- Walk coins together with the retained rows' coarse offsets. -/
@[expose] def starts := join a.coins (a.kept s)

/-- Full table and walk coins, excluding the coarse offsets. -/
@[expose] def side := join a.array a.coins

/-- All the information allowed to a marking rule in row i. -/
@[expose] def hidden (i : Fin r) := join (a.kept (s.erase i)) a.side

/-- All letters of row `i` before offset selection. -/
@[expose] def row (i : Fin r) (x : Ω) := a.array x i
/-- Coarse interval number selected in row `i`. -/
@[expose] def digit (i : Fin r) (x : Ω) := a.high x i

/-- Revealed prefixes of earlier rows and complete later rows, omitting row `i`. -/
@[expose] def back (i : Fin r) :=
  backdrop a.array (prefixes a.array (a.mask s t)) i

/-- For a retained row, `W` before revealing the start of its own coarse interval. -/
@[expose] def partialView (i : Fin r) := join (a.back s t i) (a.kept (s.erase i))
/-- The backdrop of row `i` together with the retained rows' coarse offsets. -/
@[expose] def coarseView (i : Fin r) := context a.array (a.mask s t) (a.kept s) i

/-- For a retained row, the corresponding record with the coin word given as well. -/
@[expose] def walkView (i : Fin r) := join (a.back s t i) (a.starts (s.erase i))
/-- The coarse view augmented by the shared walk coins. -/
@[expose] def fullView (i : Fin r) := context a.array (a.mask s t) (a.starts s) i

theorem kept_eq (x y : Ω) :
    a.kept s x = a.kept s y ↔ ∀ i ∈ s, a.high x i = a.high y i :=
  select_eq _ _ _ _

theorem mask_known : Gives (a.kept s) (a.mask s t) := by
  intro x y e
  funext i j
  by_cases hi : i ∈ s
  · simp [mask, (a.kept_eq s x y).mp e i hi]
  · simp [mask, hi]

theorem index_known {i : Fin r} (hi : i ∈ s) : Gives (a.starts s) (a.index t i) := by
  intro x y e
  obtain ⟨hc,hk⟩ := (join_eq _ _ _ _).mp e
  simp only [index, hc, (a.kept_eq s x y).mp hk i hi]

theorem back_known (i : Fin r) : Gives (join a.array (a.kept (s.erase i))) (a.back s t i) := by
  intro x y e
  obtain ⟨hx,hc⟩ := (join_eq _ _ _ _).mp e
  rw [back, backdrop_eq]
  refine ⟨?_,fun j _ => congrFun hx j⟩
  intro j hj
  have hm : a.mask s t x j = a.mask s t y j := by
    funext k
    by_cases h : j ∈ s
    · have q := (a.kept_eq _ _ _).mp hc j (Finset.mem_erase.mpr ⟨hj.ne,h⟩)
      simp only [mask, q]
    · simp [mask, h]
  exact (visible_eq (fun z => a.row j z) (D := fun z => a.mask s t z j) hm).mpr
    fun _ _ => congrFun (congrFun hx j) _

end PolylogExtractors.Stagger.Draw

end
