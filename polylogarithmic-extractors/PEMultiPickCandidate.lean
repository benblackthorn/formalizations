module

public import PEExactGridRegular

public section
noncomputable section

/-! # Repetition of exceptional sites across blocks -/

section

namespace PolylogExtractors.Amplify

open Classical Finset Boxes

variable {X ι J A D : Type} [Fintype ι]

/-- Each numerical site is used at most p times. -/
@[expose] def boundedCopies (site : ι → J) (p : ℕ) : Prop :=
  ∀ j, (univ.filter fun i => site i = j).card ≤ p

/-- A block number together with the site determines the occurrence. -/
theorem boundedCopies.of_injective {p : ℕ} {site : ι → J} (block : ι → Fin p)
    (inj : Function.Injective fun i => (block i, site i)) : boundedCopies site p := by
  intro j
  refine le_trans (b := (univ : Finset (Fin p)).card) ?_ (by rw [card_univ, Fintype.card_fin])
  refine card_le_card_of_injOn block (fun _ _ => mem_univ _) ?_
  intro x hx y hy h
  exact inj (Prod.ext h ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))

variable [Fintype J] {p : ℕ} {site : ι → J}

/-- Replication multiplies only the number of failed tests. -/
theorem boundedCopies.failures_le (hc : boundedCopies site p) (P : J → Prop) :
    failures (fun i => P (site i)) ≤ p * failures P := by
  let U := univ.filter fun j => ¬ P j
  have e : failures (fun i => P (site i)) =
      (univ.filter fun i => site i ∈ U).card := by
    simp only [failures, U, mem_filter, mem_univ, true_and]
  rw [e, ← sum_card_fiberwise_eq_card_filter]
  calc
    _ ≤ ∑ _j ∈ U, p := sum_le_sum fun j _ => hc j
    _ = p * failures P := by rw [sum_const, smul_eq_mul, mul_comm]; rfl

variable [Fintype X] {a : J → X → A} {d : J → X → D} {ca cd τ : ℝ} {h k B : ℕ}

/-- The exceptional mass concerns a sample, so it is charged just once across all blocks. -/
theorem marginalException.reindex (tail : marginalException a d ca cd h k τ)
    (hc : boundedCopies site p) (room : p * h ≤ B) :
    marginalException (fun i => a (site i)) (fun i => d (site i)) ca cd B k τ := by
  intro μ hμ
  refine (up hμ.1 ?_).trans (tail μ hμ)
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  by_contra! hn
  have bound := (hc.failures_le (marginalTest μ a d ca cd x)).trans
    ((Nat.mul_le_mul_left _ hn).trans room)
  exact (not_lt_of_ge bound) (mem_filter.mp hx).2

end PolylogExtractors.Amplify

end

/-! ## Marginal mark counts for two folded projections -/

section

namespace PolylogExtractors.Amplify

open Classical Finset Boxes Tower

variable {n j l r c h k la ld ra rd ca cd ha hd p B : ℕ}

/-- The mass of samples with too many violations of one folded label cap. -/
theorem wide_label_mass (budget : Folded.Budget n j l r c h)
    {μ : Word n → ℝ} (hp : Source μ k) :
    wt μ (univ.filter fun x => h < failures (fun s =>
      marginalLaw μ (Folded.project j l r s) (Folded.project j l r s x) ≤ 1 / (2 : ℝ)^c))
        ≤ (2 : ℝ)^(r*l) / 2^k := by
  have e (x : Word n) :
      failures (fun s => marginalLaw μ (Folded.project j l r s) (Folded.project j l r s x)
        ≤ 1 / (2 : ℝ)^c) = (Folded.marks j l r c μ x).card := by
    unfold failures Folded.marks
    congr 1
    ext s
    simp only [mem_filter, Folded.mark, not_le]
  simp only [e, wt, sum_filter]
  exact budget.exception hp

private theorem pair_failures {I : Type} [Fintype I] (P Q : I → Prop) :
    failures (fun i => P i ∧ Q i) ≤ failures P + failures Q := by
  unfold failures
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi
  by_cases hP : P i
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, fun hQ => hi ⟨hP, hQ⟩⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hP⟩)

-- The same input and numerical index can supply both labels.
private theorem pair_tail {X I A D : Type} [Fintype X] [Fintype I]
    (a : I → X → A) (d : I → X → D) (α δ : ℝ) {μ : X → ℝ} (hp : ∀ x, 0 ≤ μ x) :
    wt μ (univ.filter fun x => ha+hd < failures (marginalTest μ a d α δ x)) ≤
      wt μ (univ.filter fun x => ha < failures (fun i => marginalLaw μ (a i) (a i x) ≤ α)) +
      wt μ (univ.filter fun x => hd < failures (fun i => marginalLaw μ (d i) (d i x) ≤ δ)) := by
  simp only [wt, sum_filter]
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have h := pair_failures (fun i => marginalLaw μ (a i) (a i x) ≤ α)
    (fun i => marginalLaw μ (d i) (d i x) ≤ δ)
  change failures (marginalTest μ a d α δ x) ≤ _ at h
  split_ifs <;> first | linarith only [hp x] | omega

/-- Add the two list-recovery errors before repeating the numerical sites. -/
theorem wide_pair_exception (ba : Folded.Budget n j la ra ca ha)
    (bd : Folded.Budget n j ld rd cd hd) (k : ℕ) :
    marginalException (Folded.project (n := n) j la ra) (Folded.project j ld rd)
      (1 / (2 : ℝ)^ca) (1 / (2 : ℝ)^cd) (ha+hd) k
      ((2 : ℝ)^(ra*la)/2^k + (2 : ℝ)^(rd*ld)/2^k) := by
  intro μ hp
  exact (pair_tail _ _ _ _ hp.1).trans
    (add_le_add (wide_label_mass ba hp) (wide_label_mass bd hp))

/-- Arbitrary indexing by the folded field, with at most p copies per index. -/
theorem wide_marginal_exception {ι : Type} [Fintype ι] {site : ι → Word (deg j)}
    (copies : boundedCopies site p) (ba : Folded.Budget n j la ra ca ha)
    (bd : Folded.Budget n j ld rd cd hd) (room : p * (ha+hd) ≤ B) (k : ℕ) :
    marginalException (fun i => Folded.project (n := n) j la ra (site i))
      (fun i => Folded.project j ld rd (site i))
      (1 / (2 : ℝ)^ca) (1 / (2 : ℝ)^cd) B k
      ((2 : ℝ)^(ra*la)/2^k + (2 : ℝ)^(rd*ld)/2^k) :=
  (wide_pair_exception ba bd k).reindex copies room

end PolylogExtractors.Amplify

end

/-! ## Bounds in bits for every history of the folded labels -/

section

namespace PolylogExtractors.Amplify

open Classical Finset Boxes Tower

variable {n j t la ld ra rd ca cd ha hd p B u k v : ℕ}

private theorem history_bits {N a d w l : ℕ} (sites : 1 + N ≤ 2^u)
    (ha : a ≤ w) (hd : d ≤ w) (room : u*t + w + v + 2 ≤ l) :
    (1 + N : ℝ)^t * ((2 : ℝ)^a / 2^l + (2 : ℝ)^d / 2^l + (2 : ℝ)^w / 2^l) ≤
      1 / (2 : ℝ)^v := by
  have hi : (1 + N : ℝ)^t ≤ 2^(u*t) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast sites) _
  have hs : (2 : ℝ)^a + 2^d + 2^w ≤ 2^(w+2) := by
    have h₁ := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ha
    have h₂ := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd
    rw [pow_add]
    linarith only [h₁, h₂, show (0 : ℝ) ≤ 2^w by positivity]
  rw [← add_div, ← add_div]
  refine (mul_le_mul hi (div_le_div_of_nonneg_right hs (by positivity))
    (by positivity) (by positivity)).trans ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, ← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Entropy must pay for the site names, both local labels and the error exponent.
The same history pays for both list-recovery errors when t is positive. -/
theorem wide_history_mass {ι : Type} [Fintype ι] {site : ι → Word (deg j)}
    (copies : boundedCopies site p) (ba : Folded.Budget n j la ra ca ha)
    (bd : Folded.Budget n j ld rd cd hd) (count : p * (ha+hd) ≤ B)
    (sites : 1 + Fintype.card ι ≤ 2^u) (ht : 0 < t)
    (room : u*t + (la*deg j + ld*deg j)*t + v + 2 ≤ k/2)
    {μ : Word n → ℝ} (hp : Source μ k) :
    wt μ (univ.filter fun x => ¬ historyRegular
      (markTest μ (fun i => Folded.project j la ra (site i))
        (fun i => Folded.project j ld rd (site i))
        (1 / (2 : ℝ)^ca) (1 / (2 : ℝ)^cd)) B t x) ≤ 1 / (2 : ℝ)^v := by
  have h := marked_exception_mass hp (wide_marginal_exception copies ba bd count (k/2)) t
  rw [TV.card_real, TV.card_real, ← pow_add, ← pow_mul] at h
  have hw : la*deg j + ld*deg j ≤ (la*deg j + ld*deg j)*t := Nat.le_mul_of_pos_right _ ht
  exact h.trans (history_bits sites (ba.output.trans ((Nat.le_add_right _ _).trans hw))
    (bd.output.trans ((Nat.le_add_left _ _).trans hw)) room)

end PolylogExtractors.Amplify

end

/-! ## History regularity for folded address and data labels -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic
open Amplify Boxes Tower

variable {I A D : Type} [Fintype I] {n j r k e w d t u v L h m : ℕ}

/-- Marginal min-entropy threshold for `d` labels of width `e`, rounded up. -/
@[expose] def markBits (d e : ℕ) : ℕ :=
  ⌈(1-tagSlack/16)*d*e⌉₊

theorem markBits_bound (d e : ℕ) :
    1/(2:ℝ)^markBits d e ≤ bundleBound d e := by
  unfold bundleBound markBits
  rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (Nat.le_ceil _))

/-- The folded list estimate uses an integral exponent. Rounding up makes
its conditional probability test stronger than the one in the history. -/
theorem folded_steps {site : I → Word (deg j)} {p : Word n → ℝ}
    {a : I → Word n → A} {z : I → Word n → D} {la ld : ℕ}
    (copies : boundedCopies site m)
    (addr : ∀ i x y, a i x = a i y ↔
      Folded.project j la r (site i) x = Folded.project j la r (site i) y)
    (data : ∀ i x y, z i x = z i y ↔
      Folded.project j ld r (site i) x = Folded.project j ld r (site i) y)
    (ba : Folded.Budget n j la r (markBits d e) h)
    (bd : Folded.Budget n j ld r (markBits d w) h) (count : m * (h+h) ≤ L)
    (names : 1 + Fintype.card I ≤ 2^u) (ht : 0 < t)
    (room : u*t + (la*deg j + ld*deg j)*t + v + 2 ≤ k/2)
    (hp : Source p k) :
    wt p (univ.filter fun x => ¬ historyRegular (steps p a z d e w) L t x) ≤
      1/(2:ℝ)^v :=
  (regular_weaker hp.1 addr data (markBits_bound d e) (markBits_bound d w) L t).trans
    (wide_history_mass copies ba bd count names ht room hp)

end PolylogExtractors.Mosaic

end

/-! ## Whole-row folded history at the two bundled widths -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.FoldLayout
open Tower Amplify Boxes

variable {n j e f l h L t u v k r : ℕ} {p : Word n → ℝ}

theorem panel_addr (P : FoldLayout j e f l)
    (i : Cuts.State (deg j)) (x y : Word n) :
    (fun b : Fin r => (P.panel r i x b).1) = (fun b => (P.panel r i y b).1) ↔
    Folded.project j (r * P.addr) P.stride (indexWord i) x =
      Folded.project j (r * P.addr) P.stride (indexWord i) y :=
  by
    dsimp only [panel]
    exact (blocks_inj (P.widthA r)).eq_iff

theorem panel_data (P : FoldLayout j e f l)
    (i : Cuts.State (deg j)) (x y : Word n) :
    (fun b : Fin r => (P.panel r i x b).2) = (fun b => (P.panel r i y b).2) ↔
    Folded.project j (r * P.data) P.stride (indexWord i) x =
      Folded.project j (r * P.data) P.stride (indexWord i) y := by
  constructor
  · intro eq
    exact blocks_inj (P.widthD r) (funext fun b => decodeData_inj f l (congrFun eq b))
  intro eq
  simp only [panel,eq]

end PolylogExtractors.Mosaic.FoldLayout

end

/-! ## Conditional regularity of the repeated column labels -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.FoldLayout
open Tower Amplify Boxes

variable {n j e f l h L t u v k : ℕ} {p : Word n → ℝ}
  {U : Type} [Fintype U] {S : Finset (Cuts.State (deg j))}

theorem column_copies (o : U ≃ S × Cuts.State (deg j)) :
    boundedCopies (fun i => indexWord (o i).2) S.card := by
  refine boundedCopies.of_injective (fun i => S.equivFin (o i).1) ?_
  exact fun _ _ h => o.injective (Prod.ext (S.equivFin.injective (congrArg Prod.fst h))
    (indexWord_inj _ (congrArg Prod.snd h)))

theorem cell_mass (P : FoldLayout j e f l) (o : U ≃ S × Cuts.State (deg j))
    (ha : Folded.Budget n j P.addr P.stride (markBits 1 e) h)
    (hd : Folded.Budget n j P.data P.stride (markBits 1 (2*f*l)) h)
    (count : S.card * (h+h) ≤ L) (names : 1 + Fintype.card U ≤ 2^u) (ht : 0 < t)
    (room : u*t + (e + 2*f*l)*t + v + 2 ≤ k/2)
    (hp : Source p k) :
    wt p (univ.filter fun x => ¬ historyRegular (cellChecks p (cells o P.labels)) L t x) ≤
      1/(2:ℝ)^v := by
  refine folded_steps (column_copies o) ?_ ?_ ha hd count names ht ?_ hp
  · intro i x y
    change (P.cell (o i).2 x).1 = (P.cell (o i).2 y).1 ↔ _
    dsimp only [cell]
    exact (Strip.relabel_inj P.addr_eq).eq_iff
  · exact fun _ _ _ => ((decodeData_inj f l).comp (Strip.relabel_inj P.data_eq)).eq_iff
  rwa [P.addr_eq,P.data_eq]

end PolylogExtractors.Mosaic.FoldLayout

end

/-! ## The entropy requirements of the grid -/

section

namespace PolylogExtractors.Mosaic
open Tower

variable {n j e f l H k : ℕ}

/-- Total bit length of all sites in one row's panel. -/
@[expose] def panelBits (a e f l : ℕ) := bundleCount a * siteBits e f l

/-- Cell path length budget for testing up to `emptyCount H` specified rows. -/
@[expose] def walkLength (a H : ℕ) := 10 * (a * emptyCount H)

/-- Entropy allowance for recording exceptional rows and conditioning on their rectangle. -/
@[expose] def thinLength (a H : ℕ) := (a+1)*failCount a H + 20*H

/-- Cell tests are applied after disclosing a panel. The safety proof may
also condition on a rectangle of ineligible rows before this disclosure.
The two entropy halvings account for these restrictions separately. -/
structure GridPlan (P : FoldLayout j e f l) (n H k : ℕ) : Prop where
  range : IndexRange n (deg j)
  low : deg j ≤ H
  high : H ≤ n
  address : 318*(deg j:ℝ) ≤ tagSlack*e
  length : 2*deg j ≤ e
  ca : Folded.Budget n j P.addr P.stride (markBits 1 e) (exceptions (deg j))
  cd : Folded.Budget n j P.data P.stride (markBits 1 (2*f*l)) (exceptions (deg j))
  ra : Folded.Budget n j (bundleCount (deg j)*P.addr) P.stride
    (markBits (bundleCount (deg j)) e) (exceptions (deg j))
  rd : Folded.Budget n j (bundleCount (deg j)*P.data) P.stride
    (markBits (bundleCount (deg j)) (2*f*l)) (exceptions (deg j))
  cells : 3*deg j*walkLength (deg j) H + siteBits e f l*walkLength (deg j) H +
    (deg j * emptyCount H+1) + 2 ≤ (k/2/2)/2
  panels : 2*(panelBits (deg j) e f l * emptyCount H) + deg j*emptyCount H + k/2/2 ≤ k/2
  rows : 3*deg j*(4000*H) + panelBits (deg j) e f l*(4000*H) + (10*H+1) + 2 ≤ k/2
  thin : thinLength (deg j) H + k/2 ≤ k

end PolylogExtractors.Mosaic

end

/-! ## Common hypotheses on the grid for the two batch estimates -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K]
  {j e f l n s h a : ℕ} {P : FoldLayout j e f l}
  {M : Engine K (deg j) e f l}

/-- Grid sizes, mixer guarantees and folded marginal bounds for both batch estimates. -/
structure Regime (P : FoldLayout j e f l) (M : Engine K (deg j) e f l)
    (n s : ℕ) : Prop where
  hk : IndexRange n (deg j)
  low : deg j ≤ s
  high : s ≤ n
  good : M.Good (2*cutoff (deg j))
  mask : MaskTagCorrelation l M.mul M.coeff
  wide : 318*(deg j:ℝ) ≤ tagSlack*e
  ca : Folded.Budget n j P.addr P.stride (markBits 1 e) (exceptions (deg j))
  cd : Folded.Budget n j P.data P.stride (markBits 1 (2*f*l)) (exceptions (deg j))
  ra : Folded.Budget n j (bundleCount (deg j)*P.addr) P.stride
    (markBits (bundleCount (deg j)) e) (exceptions (deg j))
  rd : Folded.Budget n j (bundleCount (deg j)*P.data) P.stride
    (markBits (bundleCount (deg j)) (2*f*l)) (exceptions (deg j))

theorem Regime.spec (r : Regime P M n s) :
    Calibration (deg j) s (hitRate (deg j) s) (emptyRate (deg j) s) :=
  fine_calibration ((le_trans (by decide) r.hk.width).trans r.low)
    (le_trans (by decide) r.hk.width) (r.hk.normalizer r.high)

theorem Regime.addr (r : Regime P M n s) : 0 < P.addr := by
  have eq := P.addr_eq
  have h := r.wide
  by_contra! hn
  have z := Nat.eq_zero_of_le_zero hn
  rw [z,zero_mul] at eq
  rw [← eq,Nat.cast_zero,mul_zero] at h
  have big := (show (80:ℝ) ≤ deg j by exact_mod_cast r.hk.width)
  linarith only [big,h]

theorem Regime.onto (r : Regime P M n s) : Function.Surjective M.window :=
  M.enc.surjective.comp r.good.onto

end PolylogExtractors.Mosaic.Joint

end

/-! # The score attached to any retained subset of a labelled grid -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {S : Finset R}

/-- Centered expansion over admissible cell samples from rows `U` with panels fixed. -/
@[expose] def outcome (P : FoldLayout j e f l) (M : Engine K (deg j) e f l)
    (s : ℕ) (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (L : Y → I → Word n) (p : X → ℝ) (q : Y → ℝ)
    (U : Finset R) :=
  rowScore M.mul M.coeff M.window P M.tag (inside word U) (inside row U) F L p q
    (bins M s row U) (fun _ => True) (hitRate (deg j) s)

/-- No specified row has a hit on its assigned word pair. -/
@[expose] def blank (P : FoldLayout j e f l) (M : Engine K (deg j) e f l)
    (s : ℕ) (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (L : Y → I → Word n) (S : Finset R) (x : X) (y : Y) :=
  ∀ i ∈ S, (M.readout (fineHit (deg j) s) P.labels P.labels).count
      (F x (word i)) (L y (word i)) (row i) = 0

theorem Regime.retain (r : Regime P M n s)
    {word : R → I} {row : R → Cuts.State (deg j)}
    {F : X → I → Word n} {L : Y → I → Word n} {x : X} {y : Y}
    (small : S.card ≤ n^8) (hg : 2 + (10*scale n)*S.card ≤ lostBits (deg j)*m)
    (miss : blank P M s word row F L S x y)
    (left : ¬ poorSample P p F word row S m x) (right : ¬ poorSample P q L word row S m y) :
    1/4 ≤ (2:ℝ)^S.card * ∑ U ∈ largeParts S m, outcome P M s word row F L p q U x y ^ 2 :=
  Joint.retain r.hk r.spec.pos r.spec.small r.spec.upper small hg
    (shifted_miss P M word row F L miss) left right

end PolylogExtractors.Mosaic.Joint

end

/-! ## Keeping the sum of the cell penalties small -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I X : Type} [Fintype I] {k n : ℕ}

/-- Inverse radix for rare cells and its thirtieth power for ordinary cells. -/
@[expose] def penalty (k : ℕ) (rare : I → X → Prop) (i : I) (x : X) : ℝ :=
  if rare i x then (radix k)⁻¹ else ((radix k)⁻¹)^30

omit [Fintype I] in
theorem penalty_low (hk : IndexRange n k) (rare : I → X → Prop) (i : I) (x : X) :
    ((radix k)⁻¹)^30 ≤ penalty k rare i x := by
  have ha := one_le_two.trans (radix_large hk)
  have pos := zero_lt_one.trans_le ha
  unfold penalty
  split
  · exact (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ha)
      (by decide : 1 ≤ 30)).trans_eq (pow_one _)
  exact le_rfl

theorem radix_room (hk : IndexRange n k) : (2:ℝ)^k ≤ radix k ^ 29 := by
  have width := hk.width
  rw [radix,← pow_mul]
  exact pow_le_pow_right₀ one_le_two (by omega)

theorem penalty_small (hk : IndexRange n k) (rare : I → X → Prop)
    (hc : Fintype.card I ≤ n^10 * 2^k)
    (hs : ∀ x, (univ.filter fun i => rare i x).card ≤ n^19)
    (x : X) : 6 * ∑ i, penalty k rare i x ≤ 1 := by
  have ha := one_le_two.trans (radix_large hk)
  have pos := zero_lt_one.trans_le ha
  have size := hk.large
  have s₁ : 12 * (Fintype.card I : ℝ) ≤ radix k ^ 30 := by
    have h : 12 * Fintype.card I ≤ n^20 * 2^k := by
      apply (Nat.mul_le_mul_left 12 hc).trans
      rw [← mul_assoc]
      refine Nat.mul_le_mul_right _ ?_
      exact (Nat.mul_le_mul_right _ (by omega : 12 ≤ n)).trans
        ((pow_succ' n 10).symm.trans_le (Nat.pow_le_pow_right (by omega) (by decide)))
    have u : 12 * (Fintype.card I : ℝ) ≤ (n:ℝ)^20 * 2^k := by exact_mod_cast h
    rw [pow_succ']
    exact u.trans (mul_le_mul (radix_size hk) (radix_room hk) (by positivity) pos.le)
  have s₂ : 12 * ((univ.filter fun i => rare i x).card : ℝ) ≤ radix k := by
    have h : 12 * (univ.filter fun i => rare i x).card ≤ n^20 :=
      (Nat.mul_le_mul (by omega : 12 ≤ n) (hs x)).trans_eq (pow_succ' n 19).symm
    exact le_trans (by exact_mod_cast h) (radix_size hk)
  have bound : ∑ i, penalty k rare i x ≤
      ∑ i, ((if rare i x then (radix k)⁻¹ else 0) + ((radix k)⁻¹)^30) := by
    refine sum_le_sum fun i _ => ?_
    by_cases h : rare i x <;> simp [penalty,h]
    positivity
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,nsmul_eq_mul,
    nsmul_eq_mul,inv_pow,← div_eq_mul_inv,← div_eq_mul_inv] at bound
  have h₁ := (div_le_div_iff₀ (by positivity : 0 < radix k ^ 30) (by norm_num : (0:ℝ) < 12)).mpr
    (by rw [mul_comm,one_mul]; exact s₁ : (Fintype.card I : ℝ) * 12 ≤ 1 * radix k ^ 30)
  have h₂ := (div_le_div_iff₀ pos (by norm_num : (0:ℝ) < 12)).mpr
    (by rw [mul_comm,one_mul]; exact s₂ :
      ((univ.filter fun i => rare i x).card : ℝ) * 12 ≤ 1 * radix k)
  linarith only [bound,h₁,h₂]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Decay on the complement and on a prescribed list -/

section

namespace PolylogExtractors.Mosaic

variable {n a s r N : ℕ} {μ π : ℝ}

theorem Calibration.outside_decay (h : Calibration a s μ π) (cap : 2^a ≤ 2*N) :
    8*(1-π)^N + 1/(2:ℝ)^(10*s) ≤ 9/2^(10*s) := by
  have size : ((10*s:ℕ):ℝ) ≤ (N:ℝ)*π := by
    have x : (2:ℝ)^a ≤ 2*N := by exact_mod_cast cap
    have y := mul_le_mul_of_nonneg_right x h.positive.le
    push_cast
    linarith only [y,h.first,Nat.cast_nonneg (α := ℝ) s]
  have tiny : (1-π)^N ≤ 1/(2:ℝ)^(10*s) := by
    have step : 1-π ≤ Real.exp (-π) := by
      rw [sub_eq_add_neg,add_comm]
      exact Real.add_one_le_exp _
    apply (pow_le_pow_left₀ (sub_nonneg.mpr (h.half.trans (by norm_num))) step N).trans
    rw [← Real.exp_natCast_mul,mul_neg,Real.exp_neg,← one_div]
    apply one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^(10*s))
    apply (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le (10*s)).trans
    rwa [← Real.exp_natCast_mul,mul_one,Real.exp_le_exp]
  simp only [div_eq_mul_inv] at tiny ⊢
  linarith only [tiny]

theorem outside_sum (hs : 1 ≤ s) (eq : r*a = s) :
    ((2^a:ℕ).choose r : ℝ)*(9/2^(10*s)) ≤ 1/(2:ℝ)^s := by
  have count : ((2^a:ℕ).choose r : ℝ) ≤ 2^s := by
    exact_mod_cast (Nat.choose_le_pow (2^a) r).trans_eq
      (by rw [← pow_mul,mul_comm a,eq])
  apply (mul_le_mul_of_nonneg_right count (by positivity : 0 ≤ 9/(2:ℝ)^(10*s))).trans
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_right_comm]
  apply (mul_le_mul_of_nonneg_left (by norm_num : (9:ℝ) ≤ 2^4) (by positivity)).trans
  rw [← pow_add,← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

end PolylogExtractors.Mosaic

end

/-! ## Counting retained sets without charging for a choice of larger batch -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {J : Type} [Fintype J] {π : ℝ} {h Q : ℕ}

/-- Multiply each selected position by 256 before summing over the entire cube. -/
theorem retained_sum (hπ : 0 ≤ π) (hmean : Fintype.card J * π ≤ 400*h) (Q : ℕ) :
    ∑ S ∈ (univ : Finset (Finset J)).filter (fun S => Q ≤ 2*S.card), π^S.card ≤
      (2:ℝ)^(204800*h) / 2^(4*Q) := by
  have large : (1 + 256*π)^Fintype.card J ≤ (2:ℝ)^(204800*h) := by
    have a : 1 + 256*π ≤ Real.exp (256*π) :=
      (add_comm ..).trans_le (Real.add_one_le_exp _)
    refine (pow_le_pow_left₀ (by positivity) a _).trans ?_
    rw [← Real.exp_natCast_mul,← Real.le_log_iff_exp_le (by positivity),Real.log_pow]
    have b := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (204800*h))
    push_cast at b ⊢
    linarith only [b,hmean,Nat.cast_nonneg (α := ℝ) h]
  rw [le_div_iff₀ (by positivity),sum_mul]
  refine le_trans ?_ large
  have prod : (1 + 256*π)^Fintype.card J =
      ∑ S : Finset J, (256*π)^S.card := by
    have eq := prod_add_one (f := fun _ => (256:ℝ)*π) (univ : Finset J)
    rw [add_comm (1:ℝ)]
    simpa only [prod_const,card_univ,powerset_univ] using eq
  rw [prod]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
    (filter_subset ..) (fun _ _ _ => by positivity))
  intro S hs
  have hq := (mem_filter.mp hs).2
  rw [mul_pow,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [show (256:ℝ) = 2^8 by norm_num,← pow_mul]
  exact pow_le_pow_right₀ one_le_two (by omega)

theorem retained_small (hπ : 0 ≤ π) (hmean : Fintype.card J * π ≤ 400*h)
    (hq : 204801*h+2 ≤ Q) :
    4 * (2:ℝ)^Q * (2:ℝ)^h *
      (∑ S ∈ (univ : Finset (Finset J)).filter (fun S => Q ≤ 2*S.card), π^S.card)
      ≤ 1/(2:ℝ)^(2*Q) := by
  refine (mul_le_mul_of_nonneg_left (retained_sum hπ hmean Q) (by positivity)).trans ?_
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
    show (4:ℝ) = 2^2 by norm_num,← pow_add,← pow_add,← pow_add,← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

end PolylogExtractors.Mosaic.Joint

end

/-! ## The exceptional event controlled by the retained scores -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {X Y J : Type} [Fintype X] [Fintype Y] [Fintype J]

/-- Subsets of `J` whose sizes range from `⌈Q/2⌉` through `Q`. -/
@[expose] def retained (J : Type) [Fintype J] (Q : ℕ) :=
  (univ : Finset (Finset J)).filter fun U => Q ≤ 2*U.card ∧ U.card ≤ Q

/-- The sum of squared scores over retained subsets is at least 2^(−Q−2). -/
@[expose] def rescue (W : Finset J → X → Y → ℝ) (Q : ℕ) (x : X) (y : Y) :=
  1/4 ≤ (2:ℝ)^Q * ∑ U ∈ retained J Q, W U x y ^ 2

omit [Fintype X] [Fintype Y] in
theorem rescue_subset (W : Finset J → X → Y → ℝ) (x : X) (y : Y)
    {S : Finset J} {Q : ℕ} (hc : S.card = Q)
    (bound : 1/4 ≤ (2:ℝ)^Q * ∑ U ∈ S.powerset.filter (fun U => Q ≤ 2*U.card),
      W U x y ^ 2) : rescue W Q x y := by
  refine bound.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)) (by positivity))
  intro U hU
  obtain ⟨hs,hu⟩ := mem_filter.mp hU
  exact mem_filter.mpr ⟨mem_univ _,hu,(card_le_card (mem_powerset.mp hs)).trans_eq hc⟩

variable {p : X → ℝ} {q : Y → ℝ} {Δ : X → Y → Prop} {π : ℝ} {Q h : ℕ}

/-- Sum of `W²` on `Δ` weighted by `p x * q y`, without renormalizing. -/
@[expose] def energy (p : X → ℝ) (q : Y → ℝ) (Δ : X → Y → Prop) (W : X → Y → ℝ) :=
  ∑ x, p x * ∑ y, q y * (if Δ x y then W x y ^ 2 else 0)

/-- Bound the event probability by four times the scaled sum of energies. -/
theorem chance_le_energy {I : Type} {E : X → Y → Prop}
    (hp : Source p 0) (hq : Source q 0) (A : Finset I) (W : I → X → Y → ℝ)
    (force : ∀ x y, Δ x y → E x y → 1/4 ≤ (2:ℝ)^Q * ∑ i ∈ A, W i x y ^ 2) :
    chance p q (fun x y => Δ x y ∧ E x y) ≤
      4 * (2:ℝ)^Q * ∑ i ∈ A, energy p q Δ (W i) := by
  unfold chance energy
  rw [sum_comm (s := A),mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum,mul_left_comm,sum_comm (s := A)]
  apply mul_le_mul_of_nonneg_left _ (hp.1 x)
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_sum,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hq.1 y)
  by_cases hd : Δ x y
  · simp only [hd,ite_true,true_and]
    split
    · next he =>
        rw [mul_assoc]
        exact (show (1:ℝ) ≤ 4*(1/4) by norm_num).trans
          (mul_le_mul_of_nonneg_left (force x y hd he) (by norm_num))
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  simp [hd]

theorem rescue_bound (hp : Source p 0) (hq : Source q 0) (W : Finset J → X → Y → ℝ)
    (hπ : 0 ≤ π) (hmean : Fintype.card J * π ≤ 400*h) (hQ : 204801*h+2 ≤ Q)
    (moment : ∀ U : Finset J, U.card ≤ Q → energy p q Δ (W U) ≤ (2:ℝ)^h * π^U.card) :
    chance p q (fun x y => Δ x y ∧ rescue W Q x y) ≤ 1/(2:ℝ)^(2*Q) := by
  let A := retained J Q
  have total : ∑ U ∈ A, energy p q Δ (W U) ≤
      (2:ℝ)^h * (∑ U ∈ (univ : Finset (Finset J)).filter fun U => Q ≤ 2*U.card, π^U.card) := by
    rw [mul_sum]
    refine (sum_le_sum (fun U hU => moment U (mem_filter.mp hU).2.2)).trans ?_
    exact sum_le_sum_of_subset_of_nonneg
      (fun U hU => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hU).2.1⟩)
      (fun _ _ _ => by positivity)
  apply le_trans _ (retained_small hπ hmean hQ)
  rw [mul_assoc (4 * (2:ℝ)^Q)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left total (by positivity))
  exact chance_le_energy (Q := Q) (E := rescue W Q) hp hq A W (fun _ _ _ h => h)

end PolylogExtractors.Mosaic.Joint

end

/-! ## The repeated-row energy on a rectangle -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {κ I X Y A : Type} [LinearOrder κ] [Fintype κ] [Fintype X] [Fintype Y]
  [LinearOrder I] [Fintype I] [Fintype A] [AddCommGroup A]
  {e f l d k n : ℕ} {p : X → ℝ} {q : Y → ℝ}
  {mul : Word f → Word f → Word f} {c : Word (e/2) → Word e → Word f}
  {π : Word f →ₗ[ZMod 2] Word d} {μ : ℝ}
  {tag : κ → Word (e/2)} {a : X → κ → Site e f l} {b : Y → κ → Site e f l}
  {F : X → I → A} {L : Y → I → A} {B : κ → Finset (Word d)}

theorem moment (hc : MaskTagCorrelation l mul c) (onto : Function.Surjective π)
    (he : e ≤ 2*f*l) (room : Fintype.card κ + 1 ≤ 2^(e/2)) (wide : 318*(k:ℝ) ≤ tagSlack*e)
    (hk : IndexRange n k) (hd : d ≤ 3*k) (hμ : 0 < μ) (hm : μ ≤ 1/2)
    (rate : (2:ℝ)^k * μ ≤ k) (hb : ∀ i, ((B i).card : ℝ) = μ * 2^d)
    (hp : Source p 0) (hq : Source q 0)
    (size : Fintype.card κ ≤ n^10 * 2^k)
    (collisions : ∀ x y, Function.Injective (F x + L y) →
      (univ.filter (conflicts tag (fun i => (a x i).1 + (b y i).1))).card ≤ n^19)
    (short : Finset κ → Prop) :
    energy p q (fun x y => Function.Injective (F x + L y))
      (fun x y => fixedScore mul c π p q a b tag B short μ (x,y)) ≤
      3 * Fintype.card (I → I) * (2 * (1-μ)^Fintype.card κ) := by
  let rare (i : κ) (z : X × Y) := Function.Injective (F z.1 + L z.2) ∧
    conflicts tag (fun j => (a z.1 j).1 + (b z.2 j).1) i
  have hs (z : X × Y) : (@filter κ
    (fun i => rare i z) (fun _ => propDecidable _) univ).card ≤ n^19 := by
    by_cases h : Function.Injective (F z.1 + L z.2)
    · simpa only [rare,h,true_and] using collisions z.1 z.2 h
    simp [rare,h]
  have hit (z : X × Y) (hz : Function.Injective (F z.1 + L z.2)) (i j : κ)
      (ne : i ≠ j) (eq : tag i = tag j)
      (h : (a z.1 i).1 + (b z.2 i).1 = (a z.1 j).1 + (b z.2 j).1) :
      (radix k)⁻¹ ≤ penalty k rare i z :=
    (ite_eq_left (show rare i z from ⟨hz,j,ne,eq,h⟩)).symm.le
  have H := fixed_bound hc onto he room wide hk hd hμ hm rate hb hp hq
    (penalty_low hk rare) hit (penalty_small hk rare size hs) short
  refine le_trans (le_of_eq ?_) H
  rw [Fintype.sum_prod_type]
  unfold energy
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : Function.Injective (F x + L y) <;> simp [distinctLaw,both,h,mul_assoc]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Averaging a fixed-transcript energy estimate -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {X Y A B : Type} [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}

theorem average_twice (hp : Source p 0) (hq : Source q 0) (u : X → A) (v : Y → B)
    (G : A → B → X → Y → ℝ) (δ : ℝ)
    (bound : ∀ a b, ∑ x, freeze p u a x * ∑ y, freeze q v b y * G a b x y ≤ δ) :
    ∑ x, p x * ∑ y, q y * G (u x) (v y) x y ≤ δ := by
  let T (a : A) (x : X) := ∑ y, q y * G a (v y) x y
  change ∑ x, p x * T (u x) x ≤ δ
  rw [freeze_average hp u T]
  have inner (a : A) : ∑ x, freeze p u a x * T a x ≤ δ := by
    have eq (x : X) : T a x =
        ∑ y, q y * ∑ y', freeze q v (v y) y' * G a (v y) x y' :=
      freeze_average hq v (fun b y' => G a b x y')
    simp_rw [eq]
    have swap (x : X) : freeze p u a x * (∑ y, q y * ∑ y', freeze q v (v y) y' * G a (v y) x y') =
        ∑ y, q y * (freeze p u a x * ∑ y', freeze q v (v y) y' * G a (v y) x y') := by
      rw [mul_sum]
      exact sum_congr rfl fun y _ => mul_left_comm _ _ _
    simp only [swap]
    rw [sum_comm]
    refine le_trans ?_ (le_of_eq (by rw [← sum_mul,hq.2.1,one_mul] :
      (∑ y, q y * δ) = δ))
    refine sum_le_sum fun y _ => ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (bound a (v y)) (hq.1 y)
  exact (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (inner _) (hp.1 x)).trans_eq
    (by rw [← sum_mul,hp.2.1,one_mul])

theorem energy_average (hp : Source p 0) (hq : Source q 0) (u : X → A) (v : Y → B)
    (Δ : X → Y → Prop) (W : A → B → X → Y → ℝ) (δ : ℝ)
    (bound : ∀ a b, energy (freeze p u a) (freeze q v b) Δ (W a b) ≤ δ) :
    energy p q Δ (fun x y => W (u x) (v y) x y) ≤ δ :=
  average_twice hp hq u v (fun a b x y => if Δ x y then W a b x y ^ 2 else 0) δ bound

end PolylogExtractors.Mosaic.Joint

end

/-! # Averaging the repeated row estimate -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower
local notation "𝔽" => ZMod 2

variable {R I X Y : Type} [LinearOrder R] [Fintype R] [LinearOrder I] [Fintype I]
  [Fintype X] [Fintype Y] {j e f l d n : ℕ} {p : X → ℝ} {q : Y → ℝ}
  {mul : Word f → Word f → Word f} {c : Word (e/2) → Word e → Word f}
  {π : Word f →ₗ[𝔽] Word d} {μ : ℝ} {P : FoldLayout j e f l}
  {tag : GridIndex (deg j) ↪ Word (e/2)}
  {word : R → I} {row : R → Cuts.State (deg j)}

theorem row_moment (hc : MaskTagCorrelation l mul c) (onto : Function.Surjective π)
    (he : e ≤ 2*f*l) (room : Fintype.card (GridIndex (deg j)) + 1 ≤ 2^(e/2))
    (wide : 318*(deg j:ℝ) ≤ tagSlack*e) (ha : 0 < P.addr)
    (hk : IndexRange n (deg j)) (hd : d ≤ 3*deg j) (hμ : 0 < μ) (hm : μ ≤ 1/2)
    (rate : (2:ℝ)^deg j * μ ≤ deg j) {B : Bins R j e f l d}
    (hb : ∀ u v i, ((B u v i).card : ℝ) = μ * 2^d)
    (hp : Source p 0) (hq : Source q 0)
    (sep : ∀ r s, word r = word s → row r = row s → r = s)
    (size : Fintype.card R ≤ n^9) (F : X → I → Word n) (L : Y → I → Word n)
    (short : Finset (BoardCell R j) → Prop) :
    energy p q (fun x y => Function.Injective (F x + L y))
      (rowScore mul c π P tag word row F L p q B short μ) ≤
      6 * Fintype.card (I → I) * ((1-μ)^(2^deg j))^Fintype.card R := by
  let u := panelView P word row F
  let v := panelView P word row L
  let W (s t : R → Panel j e f l) (x : X) (y : Y) :=
    fixedScore mul c π (freeze p u s) (freeze q v t) (cellView P word F)
      (cellView P word L) (cellTag tag row) (B s t) short μ (x,y)
  refine energy_average hp hq u v _ W _ fun s t => ?_
  obtain ⟨hsize,hroom⟩ := cell_size hk size
  rw [gridCard] at room
  refine le_trans (moment hc onto he (hroom.trans room) wide hk hd hμ hm rate (hb s t)
    (freeze_source hp u s) (freeze_source hq v t)
    hsize (collision_count P ha tag word row sep F L size) short) ?_
  simp only [Cell,Fintype.card_lex,Fintype.card_prod,Cuts.State,Fintype.card_fin]
  rw [mul_comm (Fintype.card R),pow_mul]
  exact le_of_eq (by ring)

end PolylogExtractors.Mosaic.Joint

end

/-! ## The second moment of the actual retained score -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K]
  [LinearOrder R] [LinearOrder I] [Fintype I] [Fintype X] [Fintype Y]
  {j e f l n s h : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}

theorem Regime.moment (r : Regime P M n s)
    (hp : Source p 0) (hq : Source q 0) (F : X → I → Word n) (L : Y → I → Word n)
    (sep : ∀ i k, word i = word k → row i = row k → i = k)
    (budget : 6 * (Fintype.card (I → I) : ℝ) ≤ (2:ℝ)^h)
    (U : Finset R) (small : U.card ≤ n^9) :
    energy p q (fun x y => Function.Injective (F x + L y))
      (outcome P M s word row F L p q U) ≤ (2:ℝ)^h * emptyRate (deg j) s ^ U.card := by
  have hs : 1 ≤ s := (le_trans (by decide) r.hk.width).trans r.low
  have hj : 4 ≤ deg j := le_trans (by decide) r.hk.width
  have size := r.hk.normalizer r.high
  have us : Fintype.card U ≤ n^9 := by rwa [Fintype.card_coe]
  have inj : ∀ i k, inside word U i = inside word U k →
      inside row U i = inside row U k → i = k :=
    fun i k a b => Subtype.ext (sep _ _ a b)
  have key := row_moment (tag := M.tag) r.mask r.onto r.good.width r.good.room r.wide
    r.addr r.hk (by rfl : 3*deg j ≤ 3*deg j) r.spec.pos r.spec.small r.spec.upper
    (bins_size M row U hs hj size) hp hq inj us F L (fun _ => True)
  rw [Fintype.card_coe,← r.spec.eq] at key
  exact key.trans (mul_le_mul_of_nonneg_right budget (pow_nonneg r.spec.positive.le _))

end PolylogExtractors.Mosaic.Joint

end

/-! ## Cost of a missed batch under a fixed conditional law -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {X Y R : Type} [Fintype X] [Fintype Y] [LinearOrder R]
  {p : X → ℝ} {q : Y → ℝ} {D E : X → Y → Prop}
  {m h Q : ℕ} {π : ℝ}

/-- Probability bound from summing second moments after losing at most `3 * m` rows. -/
@[expose] def batchPenalty (π : ℝ) (h Q m : ℕ) :=
  4 * (2:ℝ)^h * 4^Q * π^(Q-3*m)

omit [LinearOrder R] in
theorem restricted_moment (hp : Source p 0) (hq : Source q 0)
    (π0 : 0 ≤ π) (π1 : π ≤ 1) (S : Finset R) (hc : S.card = Q)
    (W : Finset R → X → Y → ℝ)
    (moment : ∀ U ⊆ S, energy p q D (W U) ≤ (2:ℝ)^h * π^U.card)
    (force : ∀ x y, D x y → E x y →
      1/4 ≤ (2:ℝ)^Q * ∑ U ∈ largeParts S m, W U x y ^ 2) :
    chance p q (fun x y => D x y ∧ E x y) ≤ batchPenalty π h Q m := by
  let A := largeParts S m
  have cost : ∑ U ∈ A, energy p q D (W U) ≤ (2:ℝ)^Q * (2^h * π^(Q-3*m)) := by
    have card : A.card ≤ 2^Q := (card_filter_le _ _).trans_eq (by rw [card_powerset,hc])
    refine le_trans (b := ∑ _U ∈ A, (2:ℝ)^h * π^(Q-3*m)) ?_ ?_
    · refine sum_le_sum fun U hu => ?_
      obtain ⟨sub,large⟩ := mem_filter.mp hu
      exact (moment U (mem_powerset.mp sub)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one π0 π1 (by omega)) (by positivity))
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (by positivity)
  have eq : 4 * (2:ℝ)^Q * (2^Q * (2^h * π^(Q-3*m))) = batchPenalty π h Q m := by
    unfold batchPenalty
    rw [show (4:ℝ)^Q = 2^Q * 2^Q by rw [← mul_pow]; norm_num]
    ring
  rw [← eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cost (by positivity))
  exact chance_le_energy hp hq A W force

end PolylogExtractors.Mosaic.Joint

end

/-! ## An empty batch without either side's certificate -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

/-- All word sums are distinct, the rows in `S` are empty and neither side has a poor sample. -/
@[expose] def fallback (P : FoldLayout j e f l) (M : Engine K (deg j) e f l)
    (s m : ℕ) (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (L : Y → I → Word n) (p : X → ℝ) (q : Y → ℝ)
    (S : Finset R) (x : X) (y : Y) :=
  Function.Injective (F x + L y) ∧ blank P M s word row F L S x y ∧
    ¬ poorSample P p F word row S m x ∧ ¬ poorSample P q L word row S m y

theorem Regime.fallback_bound (r : Regime P M n s)
    (g : Margins n (deg j) s (Fintype.card I) h) (hp : Source p 0) (hq : Source q 0)
    (F : X → I → Word n) (L : Y → I → Word n)
    (sep : ∀ i k, word i = word k → row i = row k → i = k)
    (hm : 0 < m) (size : batch m ≤ n^8) (hs : S.card = batch m) :
    chance p q (fallback P M s m word row F L p q S) ≤
      batchPenalty (emptyRate (deg j) s) h (batch m) m := by
  have budget : 6 * (Fintype.card (I → I) : ℝ) ≤ (2:ℝ)^h := by
    rw [Fintype.card_fun]
    exact g.functions
  have small := hs.trans_le size
  have room := g.room hm
  rw [← hs] at room
  unfold fallback
  refine restricted_moment hp hq r.spec.positive.le (r.spec.half.trans (by norm_num)) S hs
    (outcome P M s word row F L p q) ?_ ?_
  · intro U sub
    have n0 := r.hk.large
    exact r.moment hp hq F L sep budget U
      ((card_le_card sub).trans (small.trans (Nat.pow_le_pow_right (by omega) (by decide))))
  rintro x y _ ⟨miss,left,right⟩
  rw [← hs]
  exact r.retain small room miss left right

end PolylogExtractors.Mosaic.Joint

end

/-! ## One matching record determines the removed factors -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {A R X Y : Type} [DecidableEq R] [Fintype Y]
  {M : R → X → Y → ℂ} {valid : X → Y → Prop} {m b : ℕ} {B : Finset R}

/-- Some record in `W` satisfies the matching condition for `x`. -/
@[expose] def matchExists (W : Finset A) (D : A → X → Prop) (x : X) :=
  ∃ a ∈ W, D a x

/-- Record `a` is the chosen witness among records matching `x`. -/
@[expose] def selected (W : Finset A) (D : A → X → Prop) (a : A) (x : X) :=
  ∃ h : matchExists W D x, h.choose = a

theorem selected_unique {W : Finset A} {D : A → X → Prop} {a b : A} {x : X}
    (ha : selected W D a x) (hb : selected W D b x) : a = b := by
  obtain ⟨h,rfl⟩ := ha
  exact hb.choose_spec

theorem selected_true {W : Finset A} {D : A → X → Prop} {a : A} {x : X}
    (ha : selected W D a x) : D a x := by
  obtain ⟨h,rfl⟩ := ha
  exact h.choose_spec.2

theorem route_step (W : Finset A) (U : A → Finset R)
    (L : A → X → Prop) (D : A → Y → Prop)
    (left : A → X → ℂ) (right : A → Y → ℂ)
    (cost : W.card ≤ 2^b) (parts : ∀ a ∈ W, U a ⊆ B ∧ m ≤ (U a).card)
    (unique : ∀ x y a c, L a x → D a y → L c x → D c y → a = c)
    (cover : ∀ x y, valid x y → (∏ i ∈ B, M i x y) ≠ 0 → ∃ a ∈ W, L a x ∧ D a y)
    (ev : ∀ x y a, a ∈ W → L a x → D a y → left a x * right a y = ∏ i ∈ U a, M i x y) :
    Step M valid B m b := by
  let u (a : A) (x : X) := if L a x then left a x else 0
  let v (a : A) (y : Y) := if D a y then right a y else 0
  refine ⟨A,W,U,fun a x y => u a x * v a y,cost,
    fun a ha => ⟨(parts a ha).1,(parts a ha).2,Price.sep _ _⟩,?_⟩
  intro S sub x y ok
  by_cases h : ∃ a ∈ W, L a x ∧ D a y
  · obtain ⟨a,ha,hl,hd⟩ := h
    rw [sum_eq_single_of_mem a ha]
    · dsimp only
      rw [show u a x = left a x from ite_eq_left hl,
        show v a y = right a y from ite_eq_left hd,ev x y a ha hl hd,mul_comm]
      exact prod_sdiff ((parts a ha).1.trans sub)
    intro c _ ne
    by_cases hc : L c x
    · have hn : ¬ D c y := fun e => ne (unique x y c a hc e hl hd)
      simp [v,hn]
    simp [u,hc]
  have zero := not_ne_iff.mp (mt (cover x y ok) h)
  rw [← prod_sdiff sub,zero,mul_zero]
  refine sum_eq_zero fun a ha => ?_
  by_cases hl : L a x
  · have hn : ¬ D a y := fun e => h ⟨a,ha,hl,e⟩
    simp [v,hn]
  simp [u,hl]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Choose a certificate on the left when available, then try the right -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {A C R X Y : Type} [DecidableEq R] [Fintype Y]
  {M : R → X → Y → ℂ} {valid : X → Y → Prop} {m b : ℕ} {B : Finset R}

theorem two_routes (W : Finset A) (V : Finset C) (S : A → Finset R) (T : C → Finset R)
    (L : A → X → Prop) (D : C → Y → Prop)
    (left : C → X → ℂ) (right : A → Y → ℂ)
    (costL : W.card ≤ 2^b) (costR : V.card ≤ 2^b)
    (partsL : ∀ a ∈ W, S a ⊆ B ∧ m ≤ (S a).card)
    (partsR : ∀ c ∈ V, T c ⊆ B ∧ m ≤ (T c).card)
    (cover : ∀ x y, valid x y → (∏ i ∈ B, M i x y) ≠ 0 →
      matchExists W L x ∨ matchExists V D y)
    (evL : ∀ x y a, a ∈ W → L a x → right a y = ∏ i ∈ S a, M i x y)
    (evR : ∀ x y c, c ∈ V → D c y → left c x = ∏ i ∈ T c, M i x y) :
    Step M valid B m (b+1) := by
  let l : A ⊕ C → X → Prop :=
    Sum.elim (selected W L) (fun _ x => ¬ matchExists W L x)
  let d : A ⊕ C → Y → Prop :=
    Sum.elim (fun _ _ => True) (selected V D)
  refine route_step (W.disjSum V) (Sum.elim S T) l d (Sum.elim (fun _ _ => 1) left)
    (Sum.elim right (fun _ _ => 1)) ?_ ?_ ?_ ?_ ?_
  · rw [card_disjSum,pow_succ,mul_two]
    exact Nat.add_le_add costL costR
  · rintro (a|c) hz
    · exact partsL a (inl_mem_disjSum.mp hz)
    exact partsR c (inr_mem_disjSum.mp hz)
  · rintro x y (a|c) (a'|c') ha hd ha' hd'
    · exact congrArg Sum.inl (selected_unique ha ha')
    · exact False.elim (ha' (Exists.choose ha))
    · exact False.elim (ha (Exists.choose ha'))
    exact congrArg Sum.inr (selected_unique hd hd')
  · intro x y good nz
    by_cases h : matchExists W L x
    · exact ⟨.inl h.choose,inl_mem_disjSum.mpr h.choose_spec.1,⟨h,rfl⟩,trivial⟩
    have g := (cover x y good nz).resolve_left h
    exact ⟨.inr g.choose,inr_mem_disjSum.mpr g.choose_spec.1,h,⟨g,rfl⟩⟩
  rintro x y (a|c) hz hl hd
  · exact (one_mul _).trans (evL x y a (inl_mem_disjSum.mp hz) (selected_true hl))
  exact (mul_one _).trans (evR x y c (inr_mem_disjSum.mp hz) (selected_true hd))

end PolylogExtractors.Mosaic.Joint

end

/-! ## Local labels are enough to remove a certified set of factors -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {R Z X Y : Type} [DecidableEq R] [Fintype Y] {B : Finset R}
  {m b : ℕ} {valid : X → Y → Prop}

/-- At most 2^b patterns cover the event, each prescribing ≥m labels in `B`. -/
@[expose] def labelCover (F : X → R → Z) (B : Finset R) (m b : ℕ) (event : X → Prop) :=
  ∃ W : Finset (Finset R × (R → Z)), W.card ≤ 2^b ∧
    (∀ z ∈ W, z.1 ⊆ B ∧ m ≤ z.1.card) ∧
    ∀ x, event x → ∃ z ∈ W, ∀ i ∈ z.1, F x i = z.2 i

theorem cover_step (M : R → Z → Z → ℂ)
    {F : X → R → Z} {L : Y → R → Z} {left : X → Prop} {right : Y → Prop}
    (hl : labelCover F B m b left) (hr : labelCover L B m b right)
    (h : ∀ x y, valid x y → (∏ i ∈ B, M i (F x i) (L y i)) ≠ 0 → left x ∨ right y) :
    Step (fun i x y => M i (F x i) (L y i)) valid B m (b+1) := by
  obtain ⟨W,hW,partW,selW⟩ := hl
  obtain ⟨V,hV,partV,selV⟩ := hr
  refine two_routes W V Prod.fst Prod.fst
    (fun z x => ∀ i ∈ z.1, F x i = z.2 i) (fun z y => ∀ i ∈ z.1, L y i = z.2 i)
    (fun z x => ∏ i ∈ z.1, M i (F x i) (z.2 i))
    (fun z y => ∏ i ∈ z.1, M i (z.2 i) (L y i)) hW hV partW partV ?_ ?_ ?_
  · exact fun x y ok nz => (h x y ok nz).imp (selW x) (selV y)
  · intro x y z _ eq
    exact prod_congr rfl fun i hi => congrArg (fun w => M i w (L y i)) (eq i hi).symm
  intro x y z _ eq
  exact prod_congr rfl fun i hi => congrArg (M i (F x i)) (eq i hi).symm

end PolylogExtractors.Mosaic.Joint

end

/-! ## A short list of inputs at a fixed history, without an entropy assumption -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify Boxes Tower

variable {X A : Type} [Fintype X] {j n l r b h : ℕ} {c : ℝ} {p : X → ℝ}

/-- For every history set, list the input words with many failures.
A null history admits no failures. -/
theorem capCandidates (hp : Source p 0) (S : Finset X) (v : X → Word n)
    (u : Cuts.State (deg j) → X → A)
    (eq : ∀ i x y, u i x = u i y ↔ Folded.project j l r (indexWord i) (v x) =
      Folded.project j l r (indexWord i) (v y))
    (budget : Folded.Budget n j l r b h) (cap : 1/(2:ℝ)^b ≤ c) :
    ∃ W : Finset (Word n), W.card ≤ 2^(r*l) ∧ ∀ x,
      h < (univ.filter fun i => ¬ labelCap p S (u i) c x).card → v x ∈ W := by
  by_cases pos : 0 < wt p S
  · let D (t : Word (deg j)) := Net.heavy (Boxes.cond p S) b
      (fun x => Folded.project j l r t (v x))
    refine ⟨_,budget.lists D (fun _ => Net.short (is_source hp.1 pos) _ _),?_⟩
    intro x bad
    refine mem_filter.mpr ⟨mem_univ _,bad.trans_le ?_⟩
    rw [← card_image_of_injective _ (indexWord_inj (deg j))]
    refine card_le_card (image_subset_iff.mpr ?_)
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    have hit : wt p S * c < wt p (S.filter fun y => u i y = u i x) :=
      lt_of_not_ge (mem_filter.mp hi).2
    refine lt_of_le_of_lt cap ?_
    unfold marginalLaw
    rw [@restrict_test X _ p S (fun y => Folded.project j l r (indexWord i) (v y) =
      Folded.project j l r (indexWord i) (v x)) (fun _ => Classical.propDecidable _),
      lt_div_iff₀ pos,mul_comm c]
    refine hit.trans_eq (congrArg (wt p) ?_)
    ext y
    simp only [mem_filter,eq]
  have zero := le_antisymm (le_of_not_gt pos) (nn hp.1 S)
  refine ⟨∅,by simp,?_⟩
  intro x bad
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.zero_le h |>.trans_lt bad)
  apply False.elim
  apply (mem_filter.mp hi).2
  unfold labelCap
  rw [zero,zero_mul]
  exact (up hp.1 (filter_subset _ S)).trans_eq zero

end PolylogExtractors.Mosaic.Joint

end
