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
theorem marginal_exception.reindex (tail : marginal_exception a d ca cd h k τ)
    (hc : boundedCopies site p) (room : p * h ≤ B) :
    marginal_exception (fun i => a (site i)) (fun i => d (site i)) ca cd B k τ := by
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
    marginal_exception (Folded.project (n := n) j la ra) (Folded.project j ld rd)
      (1 / (2 : ℝ)^ca) (1 / (2 : ℝ)^cd) (ha+hd) k
      ((2 : ℝ)^(ra*la)/2^k + (2 : ℝ)^(rd*ld)/2^k) := by
  intro μ hp
  exact (pair_tail _ _ _ _ hp.1).trans
    (add_le_add (wide_label_mass ba hp) (wide_label_mass bd hp))

/-- Arbitrary indexing by the folded field, with at most p copies per index. -/
theorem wide_marginal_exception {ι : Type} [Fintype ι] {site : ι → Word (deg j)}
    (copies : boundedCopies site p) (ba : Folded.Budget n j la ra ca ha)
    (bd : Folded.Budget n j ld rd cd hd) (room : p * (ha+hd) ≤ B) (k : ℕ) :
    marginal_exception (fun i => Folded.project (n := n) j la ra (site i))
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
    wt μ (univ.filter fun x => ¬ history_regular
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
    wt p (univ.filter fun x => ¬ history_regular (steps p a z d e w) L t x) ≤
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
    wt p (univ.filter fun x => ¬ history_regular (cellChecks p (cells o P.labels)) L t x) ≤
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

@[expose] def panelBits (a e f l : ℕ) := bundleCount a * siteBits e f l

@[expose] def walkLength (a H : ℕ) := 10 * (a * emptyCount H)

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
