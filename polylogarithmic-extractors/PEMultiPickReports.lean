module

public import Mathlib.Data.Finset.Powerset
public import PEMultiPickCandidate

public section
noncomputable section

/-! # One candidate list for both components of a cell -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify Tower

variable {X : Type} [Fintype X] {n j e f l h : ℕ} {P : FoldLayout j e f l} {p : X → ℝ}

theorem fail_union {J : Type} [Fintype J] (A D : J → Prop) :
    (univ.filter fun i => ¬ (A i ∧ D i)).card ≤
      (univ.filter fun i => ¬ A i).card + (univ.filter fun i => ¬ D i).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  by_cases a : A i
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun d => (mem_filter.mp hi).2 ⟨a,d⟩⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,a⟩)

theorem cell_list (hp : Source p 0)
    (ba : Folded.Budget n j P.addr P.stride (markBits 1 e) h)
    (bd : Folded.Budget n j P.data P.stride (markBits 1 (2*f*l)) h)
    (S : Finset X) (v : X → Word n) :
    ∃ W : Finset (Word n), W.card ≤ 2^(siteBits e f l+1) ∧ ∀ x,
      2*h < (univ.filter fun i => ¬ (
        labelCap p S (fun y => (P.cell i (v y)).1) (bundleBound 1 e) x ∧
        labelCap p S (fun y => (P.cell i (v y)).2) (bundleBound 1 (2*f*l)) x)).card →
      v x ∈ W := by
  let a (i : Cuts.State (deg j)) (y : X) := (P.cell i (v y)).1
  let d (i : Cuts.State (deg j)) (y : X) := (P.cell i (v y)).2
  obtain ⟨A,ha,key⟩ := capCandidates (l := P.addr) (r := P.stride) hp S v a
    (by intro i x y; dsimp only [a,FoldLayout.cell]; exact (Strip.relabel_inj P.addr_eq).eq_iff) ba
      (markBits_bound 1 e)
  obtain ⟨D,hd,val⟩ := capCandidates (l := P.data) (r := P.stride) hp S v d
    (by intro i x y; dsimp only [d,FoldLayout.cell]; exact ((decodeData_inj f l).comp
      (Strip.relabel_inj P.data_eq)).eq_iff)
    bd (markBits_bound 1 (2*f*l))
  refine ⟨A ∪ D,?_,?_⟩
  · have aa := ba.output
    have dd := bd.output
    rw [P.addr_eq] at aa
    rw [P.data_eq] at dd
    rw [pow_succ,mul_two]
    exact (card_union_le _ _).trans (Nat.add_le_add
      (ha.trans (Nat.pow_le_pow_right (by decide) (aa.trans (Nat.le_add_right _ _))))
      (hd.trans (Nat.pow_le_pow_right (by decide) (dd.trans (Nat.le_add_left _ _)))))
  intro x bad
  have lt := bad.trans_le (fail_union (fun i => labelCap p S (a i) (bundleBound 1 e) x)
    (fun i => labelCap p S (d i) (bundleBound 1 (2*f*l)) x))
  by_contra no
  rw [mem_union,not_or] at no
  have a' := le_of_not_gt (mt (key x) no.1)
  have d' := le_of_not_gt (mt (val x) no.2)
  rw [two_mul] at lt
  exact (not_lt_of_ge (Nat.add_le_add a' d')) lt

end PolylogExtractors.Mosaic.Joint

end

/-! ## Encode one panel and the graph of selected cell values per position -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify Tower

variable {I R X : Type} {j e f l n : ℕ} {S : Finset R}

/-- At most `20 * deg j` pairs of column indices and observed site labels. -/
abbrev Sample (j e f l : ℕ) :=
  {g : Finset (Cuts.State (deg j) × Site e f l) // g.card ≤ 20*deg j}

/-- One panel and one bounded cell sample for every selected row. -/
abbrev Transcript (S : Finset R) (j e f l : ℕ) :=
  S → Panel j e f l × Sample j e f l

/-- Graph of the label map restricted to the sampled indices. -/
@[expose] def graphOf {J A : Type} [DecidableEq J] [DecidableEq A] (w : Finset J) (u : J → A) :=
  w.image fun i => (i,u i)

theorem graphOf_mem {J A : Type} [DecidableEq J] [DecidableEq A]
    {w : Finset J} {u : J → A} {i : J} {a : A} :
    (i,a) ∈ graphOf w u ↔ i ∈ w ∧ u i = a := by
  simp [graphOf]

theorem graphOf_keys {J A : Type} [DecidableEq J] [DecidableEq A] (w : Finset J) (u : J → A) :
    (graphOf w u).image Prod.fst = w := by
  rw [graphOf,image_image]
  exact image_id

theorem graphOf_card {J A : Type} [DecidableEq J] [DecidableEq A] (w : Finset J) (u : J → A) :
    (graphOf w u).card ≤ w.card := card_image_le

/-- Record the panels and sampled cell labels of `x` on the selected rows. -/
@[expose] def transcript (P : FoldLayout j e f l) (word : R → I)
    (row : R → Cuts.State (deg j)) (F : X → I → Word n)
    (x : X) (ω : R → Finset (Cuts.State (deg j))) (ok : nice S (deg j) ω) :
    Transcript S j e f l :=
  fun i => (panelView P word row F x i.val,
    ⟨graphOf (ω i.val) (fun k => P.cell k (F x (word i.val))),
      (graphOf_card _ _).trans (ok.1 _ i.property)⟩)

/-- Sampled column indices for row `i`, empty outside the transcript's row set. -/
@[expose] def keys (v : Transcript S j e f l) (i : R) :=
  if hi : i ∈ S then (v ⟨i,hi⟩).2.val.image Prod.fst else ∅

theorem keys_transcript (P : FoldLayout j e f l) (word : R → I)
    (row : R → Cuts.State (deg j)) (F : X → I → Word n)
    (x : X) (ω : R → Finset (Cuts.State (deg j))) (ok : nice S (deg j) ω)
    {i : R} (hi : i ∈ S) :
    keys (transcript P word row F x ω ok) i = ω i := by
  rw [keys,dite_eq_left hi]
  exact graphOf_keys _ _

end PolylogExtractors.Mosaic.Joint

end

/-! ## Reconstructing the history set from a single transcript -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify Tower

variable {R I X : Type} [LinearOrder R] [Fintype X] {j e f l n : ℕ}
  {S C : Finset R} {i : R}

/-- Inputs consistent with the recorded samples on active cells preceding `(i,k)`. -/
@[expose] def observed (P : FoldLayout j e f l) (word : R → I)
    (F : X → I → Word n) (v : Transcript S j e f l) (sub : C ⊆ S) (i : R)
    (k : Cuts.State (deg j)) :=
  univ.filter fun y => ∀ u ∈ frame C i (keys v) (before (keys v i) k),
    ((ofLex u).2,cellView P (inside word C) F y u) ∈
      (v ⟨(ofLex u).1.val,sub (ofLex u).1.property⟩).2.val

omit [Fintype X] in
theorem frame_keys (P : FoldLayout j e f l) (word : R → I)
    (row : R → Cuts.State (deg j)) (F : X → I → Word n)
    (x : X) (ω : R → Finset (Cuts.State (deg j))) (ok : nice S (deg j) ω)
    (sub : C ⊆ S) (i : R) (T : Finset (Cuts.State (deg j))) :
    frame C i (keys (transcript P word row F x ω ok)) T = frame C i ω T := by
  unfold frame
  refine congrArg join (funext fun r => ?_)
  rw [keys_transcript P word row F x ω ok (sub r.property)]

theorem observed_eq (P : FoldLayout j e f l) (word : R → I)
    (row : R → Cuts.State (deg j)) (F : X → I → Word n)
    (x : X) (ω : R → Finset (Cuts.State (deg j))) (ok : nice S (deg j) ω)
    (sub : C ⊆ S) (hi : i ∈ C) (k : Cuts.State (deg j)) :
    let z := cellView P (inside word C) F
    let hist := history (fun u y => (z y u).1) (fun u y => (z y u).2)
      (frame C i ω (before (ω i) k))
    observed P word F (transcript P word row F x ω ok) sub i k =
      univ.filter fun y => hist y = hist x := by
  dsimp only
  unfold observed
  rw [keys_transcript P word row F x ω ok (sub hi),frame_keys P word row F x ω ok sub]
  refine filter_congr fun y _ => ?_
  rw [history_eq_iff]
  refine forall_congr' fun u => forall_congr' fun hu => ?_
  have mem := frame_mem (show before (ω i) k ⊆ ω i from filter_subset _ _) hu
  simp only [transcript,graphOf_mem,mem,true_and]
  exact eq_comm.trans Prod.ext_iff

end PolylogExtractors.Mosaic.Joint

end

/-! ## Lists indexed only by the recorded panels and cell readings -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify Tower

variable {R I X : Type} [LinearOrder R] [Fintype X] {j e f l n h : ℕ}
  {S C : Finset R} {i : R} {p : X → ℝ} {P : FoldLayout j e f l}

theorem sparse_list (hp : Source p 0)
    (ba : Folded.Budget n j P.addr P.stride (markBits 1 e) h)
    (bd : Folded.Budget n j P.data P.stride (markBits 1 (2*f*l)) h)
    (word : R → I) (row : R → Cuts.State (deg j)) (F : X → I → Word n)
    (v : Transcript S j e f l) (sub : C ⊆ S) (hi : i ∈ C) :
    ∃ W : Finset (Word n), W.card ≤ 2^(deg j + (siteBits e f l + 1)) ∧
      ∀ x ω, ∀ ok : nice S (deg j) ω, v = transcript P word row F x ω ok →
      sparse (scan (checks P word row F p) x) (2*h) C i ω → F x (word i) ∈ W := by
  let panels := panelView P (inside word C) (inside row C) F
  let law := freeze p panels (fun r : C => (v ⟨r.val,sub r.property⟩).1)
  have src : Source law 0 := freeze_source hp _ _
  choose W cost in_list using (fun k => cell_list src ba bd
    (observed P word F v sub i k) (fun y => F y (word i)))
  refine ⟨univ.biUnion W,card_biUnion_le.trans ?_,?_⟩
  · exact (sum_le_sum (fun k _ => cost k)).trans_eq (by
      rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,← pow_add])
  intro x ω ok hv bad
  obtain ⟨k,_,fail⟩ := bad
  refine mem_biUnion.mpr ⟨k,mem_univ _,in_list k x ?_⟩
  subst v
  rw [observed_eq P word row F x ω ok sub hi]
  refine fail.trans_le (card_le_card ?_)
  intro b hb
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  have hf := (mem_filter.mp hb).2
  rw [scan,dite_eq_left hi] at hf
  apply mt _ hf
  unfold checks cellChecks steps markTest
  dsimp only
  have he : law = freeze p panels (panels x) := rfl
  rw [he]
  refine fun h => ?_
  convert h using 2 <;> first | rfl | (ext y; simp only [mem_filter])

end PolylogExtractors.Mosaic.Joint

end

/-! ## Bit count for a row transcript -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify Tower

/-- Bits for one panel and up to `20 * a` indexed cell labels. -/
@[expose] def storage (a e f l : ℕ) :=
  bundleCount a * siteBits e f l + (a + siteBits e f l + 1)*(20*a)

theorem sample_card (j e f l : ℕ) :
    Fintype.card (Sample j e f l) ≤ 2^((deg j + siteBits e f l + 1)*(20*deg j)) := by
  unfold Sample
  rw [Fintype.card_subtype]
  refine le_trans (short_histories_card _ _) ?_
  rw [Fintype.card_prod,site_card]
  simp only [Cuts.State,Fintype.card_fin]
  rw [← pow_add,pow_mul 2 (deg j + siteBits e f l + 1),pow_succ 2,mul_two]
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.one_le_pow _ _ (by decide)) _) _

theorem panel_size (j e f l : ℕ) :
    Fintype.card (Panel j e f l) = 2^(bundleCount (deg j) * siteBits e f l) := by
  unfold Panel
  rw [panel_card]
  simp [BundleIndex]

theorem ticket_card (j e f l : ℕ) :
    Fintype.card (Panel j e f l × Sample j e f l) ≤ 2^storage (deg j) e f l := by
  rw [Fintype.card_prod,panel_size,storage,pow_add]
  exact Nat.mul_le_mul_left _ (sample_card j e f l)

/-- Finite enumeration of the possible panel and sample records for one row. -/
scoped instance ticketFinite (j e f l : ℕ) : Fintype (Panel j e f l × Sample j e f l) :=
  inferInstance

theorem storage_card {R : Type} [DecidableEq R] (S : Finset R) (j e f l : ℕ) :
    Fintype.card (Transcript S j e f l) ≤ 2^(storage (deg j) e f l*S.card) := by
  rw [Fintype.card_fun,Fintype.card_coe,pow_mul]
  exact Nat.pow_le_pow_left (ticket_card j e f l) _

end PolylogExtractors.Mosaic.Joint

end

/-! ## One record for a designated subset and one candidate per position -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {R A : Type} [DecidableEq R] [Zero A] {S : Finset R} {k m : ℕ}

/-- Extend labels on `S` by zero at all other indices. -/
@[expose] def padValue (S : Finset R) (z : S → A) (i : R) :=
  if hi : i ∈ S then z ⟨i,hi⟩ else 0

/-- Subsets of `S` of size at least `m`, paired with a list choice or zero at each index of `S`
and zero elsewhere. -/
@[expose] def catalog (W : S → Finset A) (m : ℕ) :=
  ((S.powerset.filter fun U => m ≤ U.card) ×ˢ
    Fintype.piFinset (fun i : S => insert 0 (W i))).image
      fun z => (z.1,padValue S z.2)

theorem catalog_size (W : S → Finset A) (h : ∀ i, (W i).card ≤ 2^k) :
    (catalog W m).card ≤ 2^((k+2)*S.card) := by
  refine card_image_le.trans ?_
  rw [card_product,Fintype.card_piFinset]
  have h0 (i : S) (_ : i ∈ univ) : (insert 0 (W i)).card ≤ 2^(k+1) := by
    have a := card_insert_le 0 (W i)
    have b := h i
    have c := Nat.one_le_pow k 2 (by decide)
    rw [pow_succ]
    omega
  refine (Nat.mul_le_mul (card_filter_le _ _) (prod_le_prod h0)).trans ?_
  rw [card_powerset,prod_const,card_univ,Fintype.card_coe,← pow_mul,← pow_add]
  exact le_of_eq (by congr 1; ring)

theorem catalog_large (W : S → Finset A) {v : Finset R × (R → A)}
    (hv : v ∈ catalog W m) : m ≤ v.1.card := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
  exact (mem_filter.mp (mem_product.mp hz).1).2

theorem catalog_mem (W : S → Finset A) {U : Finset R} (sub : U ⊆ S)
    (large : m ≤ U.card) (v : R → A)
    (h : ∀ i : S, i.val ∈ U → v i.val ∈ W i) :
    ∃ z ∈ catalog W m, z.1 = U ∧ ∀ i ∈ U, v i = z.2 i := by
  let w (i : S) := if i.val ∈ U then v i.val else 0
  have hw : w ∈ Fintype.piFinset (fun i : S => insert 0 (W i)) := by
    refine Fintype.mem_piFinset.mpr fun i => ?_
    by_cases hi : i.val ∈ U
    · simp only [w,hi,ite_true,mem_insert, h i hi,or_true]
    simp [w,hi]
  refine ⟨_,mem_image.mpr ⟨(U,w),mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_powerset.mpr sub,large⟩,hw⟩,rfl⟩,rfl,?_⟩
  intro i hi
  simp [padValue,w,hi,sub hi]

end PolylogExtractors.Mosaic.Joint

end

/-! ## All records of many poor positions in one batch -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify Tower

variable {R I X : Type} [LinearOrder R] [Fintype X] {j e f l n h : ℕ}
  {p : X → ℝ} {P : FoldLayout j e f l}

/-- Bits per row for the transcript, subset membership and candidate word choice. -/
@[expose] def ledgerBits (a e f l : ℕ) := storage a e f l + (a + (siteBits e f l + 1) + 2)

theorem ledgers (hp : Source p 0)
    (ba : Folded.Budget n j P.addr P.stride (markBits 1 e) h)
    (bd : Folded.Budget n j P.data P.stride (markBits 1 (2*f*l)) h)
    (word : R → I) (row : R → Cuts.State (deg j)) (F : X → I → Word n)
    (S : Finset R) (m : ℕ) :
    ∃ E : Finset (Finset R × (R → Word n)),
      E.card ≤ (S.card+1)^S.card * 2^(ledgerBits (deg j) e f l*S.card) ∧
      (∀ z ∈ E, m ≤ z.1.card) ∧
      ∀ x ω, nice S (deg j) ω →
      tooMany S m (sparse (scan (checks P word row F p) x) (2*h)) ω →
      ∃ z ∈ E, z.1 ⊆ S ∧ ∀ i ∈ z.1, F x (word i) = z.2 i := by
  let Code := Schedule S × Transcript S j e f l
  choose W cost pick using fun (w : Code) (i : S) =>
    sparse_list hp ba bd word row F w.2 (checkAt_sub S w.1 i.val) (checkAt_mem w.1 i.property)
  let L (w : Code) := catalog (W w) m
  refine ⟨univ.biUnion L,?_,?_,?_⟩
  · refine card_biUnion_le.trans ((sum_le_sum fun w _ => catalog_size (W w) (cost w)).trans ?_)
    rw [sum_const,smul_eq_mul,card_univ,show Fintype.card Code = _ from Fintype.card_prod _ _,
      schedule_card,mul_assoc,ledgerBits,add_mul (storage _ _ _ _),pow_add _ (storage _ _ _ _ * _)]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (storage_card S j e f l))
  · intro z hz
    obtain ⟨w,_,hw⟩ := mem_biUnion.mp hz
    exact catalog_large _ hw
  rintro x ω ok ⟨t,large⟩
  let w : Code := (t,transcript P word row F x ω ok)
  obtain ⟨z,hz,eq,agree⟩ := catalog_mem (W w) (filter_subset _ S) large
    (fun i => F x (word i)) (fun i hi => pick w i x ω ok rfl (mem_filter.mp hi).2)
  exact ⟨z,mem_biUnion.mpr ⟨w,mem_univ _,hz⟩,eq.subset.trans (filter_subset _ _),
    fun i hi => agree i (eq ▸ hi)⟩

end PolylogExtractors.Mosaic.Joint

end

/-! ## The cost of a certificate for a small batch -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

/-- Bits for `Q` row records and their deletion schedule when `Q + 1 ≤ 2^a`. -/
@[expose] def quoteBits (a e f l Q : ℕ) := (a + ledgerBits a e f l)*Q

omit [LinearOrder I] [Fintype R] in
theorem Regime.poor_cover (r : Regime P M n s) (g : Margins n (deg j) s (Fintype.card I) h)
    (hp : Source p 0) (F : X → I → Word n) (word : R → I) (row : R → Cuts.State (deg j))
    (S : Finset R) (m : ℕ) (hs : S.card ≤ n^8) :
    labelCover (fun x i => F x (word i)) S m (quoteBits (deg j) e f l S.card)
      (poorSample P p F word row S m) := by
  obtain ⟨W,cost,large,hit⟩ := ledgers hp r.ca r.cd word row F S m
  refine ⟨W.filter (fun z => z.1 ⊆ S),?_,?_,?_⟩
  · refine (card_filter_le _ _).trans (cost.trans ?_)
    rw [quoteBits,add_mul,pow_add,pow_mul _ (deg j)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (g.names hs) _)
  · intro z hz
    obtain ⟨ha,hb⟩ := mem_filter.mp hz
    exact ⟨hb,large z ha⟩
  rintro x ⟨ω,nice,poor⟩
  obtain ⟨z,hz,sub,eq⟩ := hit x ω nice poor
  exact ⟨z,mem_filter.mpr ⟨hz,sub⟩,eq⟩

end PolylogExtractors.Mosaic.Joint

end

/-! # Rank reduction when no batch needs the fallback -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

/-- Complex indicator of no hits at the assigned row for these two words. -/
@[expose] def clearOn (P : FoldLayout j e f l) (M : Engine K (deg j) e f l)
    (s : ℕ) (row : R → Cuts.State (deg j)) (i : R) (a b : Word n) : ℂ :=
  if (M.readout (fineHit (deg j) s) P.labels P.labels).count a b (row i) = 0 then 1 else 0

omit [LinearOrder I] [Fintype R] in
theorem Regime.certificate (r : Regime P M n s)
    (g : Margins n (deg j) s (Fintype.card I) h) (hp : Source p 0) (hq : Source q 0)
    (F : X → I → Word n) (L : Y → I → Word n)
    (word : R → I) (row : R → Cuts.State (deg j)) (size : S.card ≤ n^8)
    {valid : X → Y → Prop} (dis : ∀ x y, valid x y → Function.Injective (F x + L y))
    (ok : ∀ x y, valid x y → ¬ fallback P M s m word row F L p q S x y) :
    Step (fun i x y => clearOn P M s row i (F x (word i)) (L y (word i))) valid S m
      (quoteBits (deg j) e f l S.card + 1) := by
  refine cover_step (clearOn P M s row) (r.poor_cover g hp F word row S m size)
    (r.poor_cover g hq L word row S m size) ?_
  intro x y h nz
  by_contra! hn
  refine ok x y h ⟨dis x y h,?_,hn⟩
  intro i hi
  by_contra ne
  apply nz
  apply prod_eq_zero hi
  exact ite_eq_right ne

end PolylogExtractors.Mosaic.Joint

end

/-! ## Using repeated row indices in the readout -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

/-- Joint readout using each row's assigned word pair and grid index. -/
@[expose] def measureRows (P : FoldLayout j e f l) (M : Engine K (deg j) e f l) (s : ℕ)
    (word : R → I) (row : R → Cuts.State (deg j)) (F : X → I → Word n) (L : Y → I → Word n) :
    Readout R (Cuts.State (deg j)) X Y (Panel j e f l) (Site e f l) :=
  let V := M.readout (fineHit (deg j) s) (P.labels (n := n)) P.labels
  { left := fun i x => V.left (row i) (F x (word i))
    right := fun i y => V.right (row i) (L y (word i))
    cell := fun i k x => V.cell (row i) k (F x (word i))
    other := fun i k y => V.other (row i) k (L y (word i))
    test := fun i => V.test (row i) }

/-- Number of threshold hits in the assigned row and word pair. -/
@[expose] def measured (P : FoldLayout j e f l) (M : Engine K (deg j) e f l) (s : ℕ)
    (word : R → I) (row : R → Cuts.State (deg j)) (F : X → I → Word n) (L : Y → I → Word n)
    (i : R) (x : X) (y : Y) :=
  (M.readout (fineHit (deg j) s) P.labels P.labels).count (F x (word i)) (L y (word i)) (row i)

/-- Logarithmic rank allowance for a panel and the truncated inclusion-exclusion test. -/
@[expose] def cutPrice (a e f l : ℕ) :=
  panelBits a e f l + cutoff a * (a+1+siteBits e f l)

omit [LinearOrder I] [Fintype I] [LinearOrder R] [Fintype R] in
theorem measured_cut (P : FoldLayout j e f l) (M : Engine K (deg j) e f l) (s : ℕ)
    (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (L : Y → I → Word n) (i : R) :
    Price (cutPrice (deg j) e f l) (fun x y =>
      (cut (cutoff (deg j)) (measured P M s word row F L i x y) : ℂ)) := by
  let : Fintype (Panel j e f l) := inferInstance
  have hj : Fintype.card (Cuts.State (deg j)) + 1 ≤ 2^(deg j+1) := by
    rw [Fintype.card_fin,pow_succ,mul_two]
    exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by decide)) _
  exact (measureRows P M s word row F L).price (t := cutoff (deg j)) i hj
    (panel_size j e f l).le (site_card e f l).le

end PolylogExtractors.Mosaic.Joint

end

/-! ## Short lists for failure of the two panel caps -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

open Amplify Tower

variable {X K : Type} [Fintype X] [Field K] [Algebra (ZMod 2) K]
  {n j e f l s : ℕ} {P : FoldLayout j e f l} {p : X → ℝ}
  {M : Engine K (deg j) e f l}

/-- The observed panel address and data each meet their mass cap relative to the weight of `S`. -/
@[expose] def panelPass (p : X → ℝ) (S : Finset X) (P : FoldLayout j e f l)
    (v : X → Word n) (x : X) (i : Cuts.State (deg j)) :=
  let d := bundleCount (deg j)
  labelCap p S (fun y b => (P.panel d i (v y) b).1) (bundleBound d e) x ∧
  labelCap p S (fun y b => (P.panel d i (v y) b).2) (bundleBound d (2*f*l)) x

theorem Regime.panel_list (r : Regime P M n s) (hp : Source p 0)
    (S : Finset X) (v : X → Word n) :
    ∃ W : Finset (Word n), W.card ≤ 2^(panelBits (deg j) e f l + 1) ∧
      ∀ x, 2*exceptions (deg j) < (univ.filter fun i => ¬ panelPass p S P v x i).card →
      v x ∈ W := by
  let d := bundleCount (deg j)
  let a (i : Cuts.State (deg j)) (x : X) (b : Fin d) := (P.panel d i (v x) b).1
  let z (i : Cuts.State (deg j)) (x : X) (b : Fin d) := (P.panel d i (v x) b).2
  obtain ⟨A,ha,key⟩ := capCandidates (l := d*P.addr) (r := P.stride) hp S v a
    (fun i x y => P.panel_addr i (v x) (v y)) r.ra (markBits_bound d e)
  obtain ⟨D,hd,val⟩ := capCandidates (l := d*P.data) (r := P.stride) hp S v z
    (fun i x y => P.panel_data i (v x) (v y)) r.rd (markBits_bound d (2*f*l))
  refine ⟨A ∪ D,?_,?_⟩
  · have aa := r.ra.output
    have dd := r.rd.output
    rw [P.widthA] at aa
    rw [P.widthD] at dd
    rw [pow_succ,mul_two,panelBits,siteBits,mul_add]
    exact (card_union_le _ _).trans (Nat.add_le_add
      (ha.trans (Nat.pow_le_pow_right (by decide) (aa.trans (Nat.le_add_right _ _))))
      (hd.trans (Nat.pow_le_pow_right (by decide) (dd.trans (Nat.le_add_left _ _)))))
  intro x bad
  have eq : (univ.filter fun i => ¬ panelPass p S P v x i) =
      (univ.filter fun i => ¬ (labelCap p S (a i) (bundleBound d e) x ∧
        labelCap p S (z i) (bundleBound d (2*f*l)) x)) := by
    exact filter_congr fun _ _ => Iff.rfl
  rw [eq] at bad
  have lt := bad.trans_le (fail_union (fun i => labelCap p S (a i) (bundleBound d e) x)
    (fun i => labelCap p S (z i) (bundleBound d (2*f*l)) x))
  by_contra no
  rw [mem_union,not_or] at no
  have a' := le_of_not_gt (mt (key x) no.1)
  have d' := le_of_not_gt (mt (val x) no.2)
  rw [two_mul] at lt
  exact (not_lt_of_ge (Nat.add_le_add a' d')) lt

end PolylogExtractors.Mosaic.Joint

end

/-! ## Counting prefixes of an ordered set and disjoint row fibres -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

open Amplify

variable {R I A X : Type} [LinearOrder R] [Fintype R] [Fintype I]
  {T : Finset R} {k : ℕ}

theorem prefix_count (T : Finset R) :
    (univ.image (before T)).card ≤ T.card+1 := by
  let U := univ.image (before T)
  have inj : Set.InjOn (@card R) ↑U := by
    intro u hu v hv eq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    rcases le_total i j with h|h
    · exact eq_of_subset_of_card_le
        (fun u hu => mem_filter.mpr ⟨(mem_filter.mp hu).1,lt_of_lt_of_le
          (mem_filter.mp hu).2 h⟩) eq.ge
    exact (eq_of_subset_of_card_le
      (fun u hu => mem_filter.mpr ⟨(mem_filter.mp hu).1,lt_of_lt_of_le
        (mem_filter.mp hu).2 h⟩) eq.le).symm
  rw [← card_image_of_injOn inj]
  refine (card_le_card (t := range (T.card+1)) ?_).trans_eq (card_range _)
  refine image_subset_iff.mpr ?_
  rintro _ h
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact mem_range.mpr (Nat.lt_succ_of_le (card_filter_le _ _))

theorem fibre_count (word : R → I) (row : R → A)
    (sep : ∀ i j, word i = word j → row i = row j → i = j)
    (T : Finset R) (bad : R → Prop) (E : Finset R → I → Finset A)
    (small : ∀ U i, (E U i).card ≤ k)
    (sub : ∀ i, bad i → row i ∈ E (before T i) (word i)) :
    (univ.filter bad).card ≤ (T.card+1)*Fintype.card I*k := by
  let J := (univ.image (before T)) ×ˢ (univ : Finset I)
  let f (i : R) : (Finset R × I) × A := ((before T i,word i),row i)
  have inj : Function.Injective f := fun i j eq =>
    sep i j (congrArg (fun z => z.1.2) eq) (congrArg Prod.snd eq)
  let D (z : Finset R × I) := (E z.1 z.2).image fun a => (z,a)
  rw [← card_image_of_injective _ inj]
  refine le_trans (card_le_card (t := J.biUnion D) ?_) ?_
  · refine image_subset_iff.mpr fun i hi => ?_
    exact mem_biUnion.mpr ⟨(before T i,word i),mem_product.mpr
      ⟨mem_image_of_mem _ (mem_univ _),mem_univ _⟩,
      mem_image_of_mem _ (sub i (mem_filter.mp hi).2)⟩
  refine card_biUnion_le.trans ((sum_le_sum
    (fun z _ => show (D z).card ≤ k from card_image_le.trans (small _ _))).trans ?_)
  unfold J
  rw [sum_const,smul_eq_mul,card_product,card_univ]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (prefix_count T))

end PolylogExtractors.Mosaic.Joint

end

/-! ## Recovering the exact history for the next row from the disclosed panels -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

open Amplify Tower

variable {R I X : Type} [LinearOrder R] [Fintype X] {n j e f l : ℕ}

/-- A row of `R` paired with a column or panel position. -/
abbrev SiteIndex (R : Type) (a : ℕ) := Slot R (Cuts.State a) (BundleIndex a)
/-- One complete panel of site labels per row in `T`. -/
abbrev Panels (T : Finset R) (j e f l : ℕ) := T → Panel j e f l

/-- Replace the abstract row by its assigned grid row, preserving the slot. -/
@[expose] def atRow (row : R → Cuts.State (deg j)) (i : SiteIndex R (deg j)) :
    GridIndex (deg j) := ⟨row i.1,i.2⟩

/-- Site label projected from the assigned word at its corresponding grid slot. -/
@[expose] def unfoldRows (P : FoldLayout j e f l) (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (x : X) (i : SiteIndex R (deg j)) :=
  P.labels (F x (word i.1)) (atRow row i)

/-- Test both panel marginals given the panels on the supplied set of rows. -/
@[expose] def pass (P : FoldLayout j e f l) (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (p : X → ℝ) (x : X) :=
  rowChecks p (unfoldRows P word row F) x

/-- All panel labels revealed at the selected pivot rows. -/
@[expose] def disclose (P : FoldLayout j e f l) (word : R → I)
    (row : R → Cuts.State (deg j)) (F : X → I → Word n) (T : Finset R)
    (x : X) : Panels T j e f l :=
  panelView P (inside word T) (inside row T) F x

/-- Inputs agreeing with the prescribed panels on the intersection of `T` and `U`. -/
@[expose] def readPanels (P : FoldLayout j e f l) (word : R → I)
    (row : R → Cuts.State (deg j)) (F : X → I → Word n) (T : Finset R)
    (z : Panels T j e f l) (U : Finset R) :=
  univ.filter fun y => ∀ i : T, i.val ∈ U → disclose P word row F T y i = z i

theorem readPanels_eq (P : FoldLayout j e f l) (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (T : Finset R) (U : Finset R) (sub : U ⊆ T) (x : X) :
    let z := unfoldRows P word row F
    let hist := history (fun i y b => (z y ⟨i,.inr b⟩).1) (fun i y b => (z y ⟨i,.inr b⟩).2) U
    readPanels P word row F T (disclose P word row F T x) U =
      univ.filter fun y => hist y = hist x := by
  dsimp only
  unfold readPanels
  refine filter_congr fun y _ => ?_
  rw [history_eq_iff]
  constructor
  · intro h i hi
    have he := h ⟨i,sub hi⟩ hi
    exact ⟨funext fun b => congrArg Prod.fst (congrFun he b),
      funext fun b => congrArg Prod.snd (congrFun he b)⟩
  intro h i hi
  exact funext fun b => Prod.ext (congrFun (h i.val hi).1 b) (congrFun (h i.val hi).2 b)

end PolylogExtractors.Mosaic.Joint

end

/-! ## Exponential savings on every batch with one failing side -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {a n T m h s q t : ℕ} {A π : ℝ}

theorem discount (hA : 0 ≤ A) (hp : 0 ≤ π) (cost : A*π ≤ 1/2^t)
    (ha : A ≤ 2^a) (r : 3*m ≤ q)
    (room : 2+h+2*q+a*(3*m)+40*h ≤ t*(q-3*m)) :
    A^q * batchPenalty π h q m ≤ 1/(2:ℝ)^(40*h) := by
  have eq : A^q * batchPenalty π h q m =
      (2:ℝ)^(2+h+2*q)*A^(3*m)*(A*π)^(q-3*m) := by
    unfold batchPenalty
    rw [pow_add,pow_mul,mul_pow,pow_add,show (2:ℝ)^2 = 4 by norm_num]
    rw [show A^q = A^(3*m) * A^(q-3*m) by rw [← pow_add,Nat.add_sub_of_le r]]
    ring
  rw [eq]
  refine le_trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA ha _) (by positivity))
    (pow_le_pow_left₀ (mul_nonneg hA hp) cost _) (by positivity) (by positivity)) ?_
  rw [div_pow,one_pow,← pow_mul,← pow_mul,← pow_add,← mul_div_assoc,mul_one,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ one_le_two room

theorem Margins.saving (g : Margins n a s T h) (hm : m = smallKeep a h) :
    2+h+2*batch m+a*(3*m)+40*h ≤ lostBits a*(batch m-3*m) := by
  have hs := g.index.scale
  have hh := g.positive
  have h1 : 1024*h ≤ a*m := by
    refine (Nat.mul_le_mul_left 1024
      (pivot_counts (by have := g.index.width; omega : 1 ≤ a) g.base).1).trans_eq ?_
    rw [hm,smallKeep,mul_left_comm]
  have h2 : 8*batch m ≤ a*m := by
    have hsn : 1 ≤ scale n := by unfold scale; omega
    rw [batch,← mul_assoc]
    exact Nat.mul_le_mul_right _ ((by unfold batchScale ratio slackDen; decide :
      8*ratio ≤ batchScale).trans ((Nat.le_mul_of_pos_right _ hsn).trans g.width))
  have h3 : 64*(a*m) ≤ lostBits a*(batch m-3*m) := by
    rw [batch,← Nat.sub_mul,← mul_assoc,← mul_assoc]
    apply Nat.mul_le_mul_right
    refine (Nat.mul_le_mul_left 64 (lost_size (by omega : slackDen ≤ a))).trans ?_
    rw [← mul_assoc,mul_comm]
    exact Nat.mul_le_mul_left _ (by unfold ratio slackDen; decide)
  rw [mul_left_comm a]
  omega

end PolylogExtractors.Mosaic.Joint

end

/-! ## Probability calculations for the independent laws -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Boxes

variable {X Y : Type} [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}
  {E F G : X → Y → Prop} {u v w : ℝ}

theorem chance_swap (p : X → ℝ) (q : Y → ℝ) (E : X → Y → Prop) :
    chance p q E = chance q p (fun y x => E x y) := by
  simp only [chance,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun y _ => sum_congr rfl fun x _ => mul_left_comm _ _ _)

theorem chance_three (hp : Source p 0) (hq : Source q 0) {D : X → Y → Prop}
    (he : chance p q E ≤ u) (hf : chance p q F ≤ v) (hg : chance p q G ≤ w)
    (cover : ∀ x y, D x y → ¬ E x y → ¬ F x y → G x y) :
    chance p q D ≤ u+(v+w) := by
  refine le_trans (chance_mono hp hq ?_) ((chance_add hp hq E (fun x y => F x y ∨ G x y)).trans
    (add_le_add he ((chance_add hp hq F G).trans (add_le_add hf hg))))
  intro x y hd
  by_cases e : E x y
  · exact Or.inl e
  by_cases f : F x y
  · exact Or.inr (Or.inl f)
  exact Or.inr (Or.inr (cover x y hd e f))

/-- Condition on `S` if its mass is positive, otherwise retain `p`. -/
@[expose] def hold (p : X → ℝ) (S : Finset X) := freeze p (fun x => x ∈ S) True

theorem hold_source (hp : Source p 0) (S : Finset X) : Source (hold p S) 0 :=
  freeze_source hp _ _

theorem hold_point (hp : Source p 0) (S : Finset X) (x : X) :
    (if x ∈ S then p x else 0) = wt p S * hold p S x := by
  have eq : fiberAt (fun x => x ∈ S) True = S := by ext y; simp [fiberAt]
  rw [hold,freeze,eq]
  split
  · next hx =>
      split
      · next h => rw [Boxes.cond,ite_eq_left hx,mul_div_cancel₀ _ h.ne']
      next h =>
        have z := le_antisymm (le_of_not_gt h) (nn hp.1 S)
        have zx := le_antisymm ((single_le_sum (f := p) (fun i _ => hp.1 i) hx).trans_eq z) (hp.1 x)
        rw [z,zx,zero_mul]
  next hx =>
    split
    · rw [Boxes.cond,ite_eq_right hx,mul_zero]
    next h => rw [le_antisymm (le_of_not_gt h) (nn hp.1 S),zero_mul]

end PolylogExtractors.Mosaic.Joint

end

/-! # Summing restrictions to batches failing on one common side -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Boxes

variable {R X Y : Type} [Fintype R] [Fintype X] [Fintype Y]
  {p : X → ℝ} {q : Y → ℝ} {A v : ℕ} {δ : ℝ}

theorem chance_hold (hp : Source p 0) (q : Y → ℝ) (S : Finset X) (E : X → Y → Prop) :
    chance p q (fun x y => x ∈ S ∧ E x y) = wt p S * chance (hold p S) q E := by
  unfold chance
  rw [mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_assoc,← hold_point hp S x]
  by_cases hx : x ∈ S <;> simp [hx]

/-- Inputs failing the designated test in every row of `S`. -/
@[expose] def failSet (bad : R → X → Prop) (S : Finset R) :=
  univ.filter fun x => ∀ i ∈ S, bad i x

theorem fail_mass (hp : Source p 0) (bad : R → X → Prop) (v : ℕ)
    (few : ∀ x, (univ.filter fun i => bad i x).card ≤ A) :
    ∑ S ∈ powersetCard v univ, wt p (failSet bad S) ≤ (A:ℝ)^v := by
  simp only [wt,failSet,sum_filter]
  rw [sum_comm]
  have eq : (A:ℝ)^v = ∑ x, p x * (A:ℝ)^v := by rw [← sum_mul,hp.2.1,one_mul]
  rw [eq]
  refine sum_le_sum fun x _ => ?_
  let V := univ.filter fun i => bad i x
  have filt : ((powersetCard v univ).filter fun S => ∀ i ∈ S, bad i x) = powersetCard v V := by
    ext S
    simp only [mem_filter,mem_powersetCard,subset_univ,true_and,V]
    constructor
    · exact fun h => ⟨fun i hi => mem_filter.mpr ⟨mem_univ _,h.2 i hi⟩,h.1⟩
    exact fun h => ⟨h.2,fun i hi => (mem_filter.mp (h.1 hi)).2⟩
  rw [← sum_filter,filt,sum_const,card_powersetCard,nsmul_eq_mul,mul_comm]
  have h : V.card.choose v ≤ A^v := by
    by_cases hv : v = 0
    · simp [hv]
    exact (Nat.choose_le_sub_pow V.card v).trans (Nat.pow_le_pow_left
      ((show V.card+1-v ≤ V.card by omega).trans (few x)) v)
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (hp.1 x)

theorem sum_restrictions (hp : Source p 0) (hq : Source q 0)
    (bad : R → X → Prop) (E : Finset R → X → Y → Prop) (pos : 0 ≤ δ)
    (few : ∀ x, (univ.filter fun i => bad i x).card ≤ A)
    (cost : ∀ S : Finset R, S.card = v → chance (hold p (failSet bad S)) q (E S) ≤ δ) :
    chance p q (fun x y => ∃ S ∈ powersetCard v univ, x ∈ failSet bad S ∧ E S x y) ≤
      (A:ℝ)^v * δ := by
  let D (S : Finset R) (x : X) (y : Y) := x ∈ failSet bad S ∧ E S x y
  let V := powersetCard v (univ : Finset R)
  have mass : ∑ S ∈ V, chance p q (D S) ≤ (A:ℝ)^v * δ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (fail_mass hp bad v few) pos)
    rw [sum_mul]
    refine sum_le_sum fun S hS => ?_
    exact (chance_hold hp q _ (E S)).trans_le
      (mul_le_mul_of_nonneg_left (cost S (mem_powersetCard.mp hS).2) (nn hp.1 _))
  refine le_trans ?_ mass
  unfold chance
  rw [sum_comm (s := V)]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum,sum_comm (s := V)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (hp.1 x)
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hq.1 y)
  have nn' (S : Finset R) (_ : S ∈ V) : (0:ℝ) ≤ @ite ℝ (D S x y) (propDecidable _) 1 0 :=
    by split <;> simp
  split
  · next h =>
      obtain ⟨S,hS,e⟩ := h
      have h' := single_le_sum nn' hS
      rw [ite_eq_left (show D S x y from e)] at h'
      exact h'
  exact sum_nonneg nn'

end PolylogExtractors.Mosaic.Joint

end

/-! ## Choose the law separately for each numerical batch -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

/-- Every row of some batch fails and `fallback` holds under the batch's laws. -/
@[expose] def sideError (P : FoldLayout j e f l) (M : Engine K (deg j) e f l)
    (s m : ℕ) (word : R → I) (row : R → Cuts.State (deg j)) (F : X → I → Word n)
    (L : Y → I → Word n) (left : Finset R → X → ℝ) (right : Finset R → Y → ℝ)
    (bad : R → X → Y → Prop) (x : X) (y : Y) :=
  ∃ S ∈ powersetCard (batch m) (univ : Finset R), (∀ i ∈ S, bad i x y) ∧
    fallback P M s m word row F L (left S) (right S) S x y

omit [LinearOrder I] in
theorem Regime.side_cost (r : Regime P M n s)
    (g : Margins n (deg j) s (Fintype.card I) h)
    {left : Finset R → X → ℝ} {right : Finset R → Y → ℝ}
    (hl : ∀ S, Source (left S) 0) (hr : ∀ S, Source (right S) 0)
    (F : X → I → Word n) (L : Y → I → Word n)
    (word : R → I) (row : R → Cuts.State (deg j)) (size : batch m ≤ n^8)
    (bad : R → X → Y → Prop) {valid : X → Y → Prop}
    (dis : ∀ x y, valid x y → Function.Injective (F x + L y))
    (ok : ∀ x y, valid x y → ¬ sideError P M s m word row F L left right bad x y)
    {D : ℕ} (pool : ∀ U : Finset R, U.card < batch m → pricedOn valid D
      (fun x y => ∏ i ∈ U, clearOn P M s row i (F x (word i)) (L y (word i))))
    (k : ℕ) (S : Finset R) (hs : S.card < batch m + k*m)
    (free : ∀ U : Finset R, Price 0 (fun x y =>
      if U = S.filter (fun i => bad i x y) then 1 else 0)) :
    pricedOn valid (S.card + (k * (quoteBits (deg j) e f l (batch m) + 1) + D))
      (fun x y => ∏ i ∈ S, if bad i x y then
        clearOn P M s row i (F x (word i)) (L y (word i)) else 1) := by
  refine filter_price (M := fun i x y => clearOn P M s row i (F x (word i)) (L y (word i)))
    S free ?_
  intro U sub
  refine patch (q := batch m) ?_ ?_ k U ((card_le_card sub).trans_lt hs)
  · intro T ht
    obtain ⟨A,cost,eq⟩ := pool T ht
    exact ⟨A,cost,fun x y h _ => eq x y h⟩
  intro B hb
  have he := hb.trans_le size
  have eq := congrArg (fun u => quoteBits (deg j) e f l u + 1) hb
  rw [← show quoteBits (deg j) e f l B.card + 1 = _ from eq]
  refine r.certificate g (hl B) (hr B) F L word row he (fun x y h => dis x y h.1) ?_
  exact fun x y h a =>
    ok x y h.1 ⟨B,mem_powersetCard.mpr ⟨subset_univ _,hb⟩,h.2,a⟩

end PolylogExtractors.Mosaic.Joint

end

/-! ## One-sided restrictions for both orientations of a batch -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

/-- Condition the source on simultaneous row failures, retaining it for a null event. -/
@[expose] def restricted (p : X → ℝ) (bad : R → X → Prop) (S : Finset R) :=
  hold p (failSet bad S)

/-- A batch fails on the left and satisfies `fallback` after conditioning the left source. -/
@[expose] def errorL (P : FoldLayout j e f l) (M : Engine K (deg j) e f l)
    (s m : ℕ) (word : R → I) (row : R → Cuts.State (deg j)) (F : X → I → Word n)
    (L : Y → I → Word n) (p : X → ℝ) (q : Y → ℝ) (bad : R → X → Prop) :=
  sideError P M s m word row F L (restricted p bad) (fun _ => q) (fun i x _ => bad i x)

/-- A batch fails on the right and satisfies `fallback` after conditioning the right source. -/
@[expose] def errorR (P : FoldLayout j e f l) (M : Engine K (deg j) e f l)
    (s m : ℕ) (word : R → I) (row : R → Cuts.State (deg j)) (F : X → I → Word n)
    (L : Y → I → Word n) (p : X → ℝ) (q : Y → ℝ) (bad : R → Y → Prop) :=
  sideError P M s m word row F L (fun _ => p) (restricted q bad) (fun i _ y => bad i y)

theorem Regime.massL (r : Regime P M n s) (g : Margins n (deg j) s (Fintype.card I) h)
    (hp : Source p 0) (hq : Source q 0)
    (F : X → I → Word n) (L : Y → I → Word n)
    (sep : ∀ i k, word i = word k → row i = row k → i = k)
    (hm : 0 < m) (size : batch m ≤ n^8) {A : ℕ} (bad : R → X → Prop)
    (few : ∀ x, (univ.filter fun i => bad i x).card ≤ A) :
    chance p q (errorL P M s m word row F L p q bad) ≤
      (A:ℝ)^(batch m)*batchPenalty (emptyRate (deg j) s) h (batch m) m := by
  have he := r.spec.positive
  let E (S : Finset R) := fallback P M s m word row F L (restricted p bad S) q S
  refine le_trans (chance_mono hp hq ?_) (sum_restrictions hp hq bad E
    (by unfold batchPenalty; positivity) few ?_)
  · rintro x y ⟨S,hS,left,err⟩
    exact ⟨S,hS,by simpa only [failSet,mem_filter,mem_univ,true_and] using left,err⟩
  exact fun _ hs => r.fallback_bound g (hold_source hp _) hq F L sep hm size hs

theorem Regime.massR (r : Regime P M n s) (g : Margins n (deg j) s (Fintype.card I) h)
    (hp : Source p 0) (hq : Source q 0)
    (F : X → I → Word n) (L : Y → I → Word n)
    (sep : ∀ i k, word i = word k → row i = row k → i = k)
    (hm : 0 < m) (size : batch m ≤ n^8) {A : ℕ} (bad : R → Y → Prop)
    (few : ∀ y, (univ.filter fun i => bad i y).card ≤ A) :
    chance p q (errorR P M s m word row F L p q bad) ≤
      (A:ℝ)^(batch m)*batchPenalty (emptyRate (deg j) s) h (batch m) m := by
  have he := r.spec.positive
  let E (S : Finset R) (y : Y) (x : X) :=
    fallback P M s m word row F L p (restricted q bad S) S x y
  rw [chance_swap]
  refine le_trans (chance_mono hq hp ?_) (sum_restrictions hq hp bad E
    (by unfold batchPenalty; positivity) few ?_)
  · rintro y x ⟨S,hS,right,err⟩
    exact ⟨S,hS,by simpa only [failSet,mem_filter,mem_univ,true_and] using right,err⟩
  intro S hs
  rw [chance_swap]
  exact r.fallback_bound g hp (hold_source hq _) F L sep hm size hs

end PolylogExtractors.Mosaic.Joint

end

/-! ## Pay for the two orientations under their original laws -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

/-- Allowance for failing rows whose assigned words escape the reported lists. -/
@[expose] def rowLimit (n a : ℕ) := n^9 * exceptions a

theorem Regime.discount (r : Regime P M n s) {T : ℕ} (g : Margins n (deg j) s T h)
    (hm : m = smallKeep (deg j) h) :
    (rowLimit n (deg j) : ℝ)^batch m *
      batchPenalty (emptyRate (deg j) s) h (batch m) m ≤ 1/(2:ℝ)^(40*h) := by
  have hn := g.index.large
  have ht : n^9 * (400*s) ≤ n^20 := by
    have z : 400*s ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul (by omega) g.high
    refine (Nat.mul_le_mul_left _ z).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have le := g.index.charge ht (p := emptyRate (deg j) s) (by exact_mod_cast r.spec.last)
  have cap : rowLimit n (deg j) ≤ 2^deg j := by
    have b := (Nat.pow_le_pow_right (show 0 < n by omega) (by decide : 9 ≤ 20)).trans
      g.index.reserve
    refine (Nat.mul_le_mul_right (exceptions (deg j)) b).trans ?_
    rw [mul_comm,← g.index.identity]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  exact Joint.discount (Nat.cast_nonneg _) r.spec.positive.le le (by exact_mod_cast cap)
    ((Nat.mul_le_mul_right _ (by decide : 3 ≤ 6)).trans (batch_reserve _)) (g.saving hm)

/-- Some batch fails entirely on one side and satisfies `fallback` after conditioning that side’s
source. -/
@[expose] def incorrect (P : FoldLayout j e f l) (M : Engine K (deg j) e f l)
    (s m : ℕ) (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (L : Y → I → Word n) (p : X → ℝ) (q : Y → ℝ)
    (A : R → X → Prop) (B : R → Y → Prop) (x : X) (y : Y) :=
  errorL P M s m word row F L p q A x y ∨ errorR P M s m word row F L p q B x y

theorem Regime.incorrect_bound (r : Regime P M n s)
    (g : Margins n (deg j) s (Fintype.card I) h) (hp : Source p 0) (hq : Source q 0)
    (F : X → I → Word n) (L : Y → I → Word n)
    (sep : ∀ i k, word i = word k → row i = row k → i = k)
    (hm : m = smallKeep (deg j) h) (A : R → X → Prop) (B : R → Y → Prop)
    (fewA : ∀ x, (univ.filter fun i => A i x).card ≤ rowLimit n (deg j))
    (fewB : ∀ y, (univ.filter fun i => B i y).card ≤ rowLimit n (deg j)) :
    chance p q (incorrect P M s m word row F L p q A B) ≤ 2/(2:ℝ)^(40*h) := by
  have pos : 0 < m := by rw [hm]; unfold smallKeep pivotCount; positivity
  have size : batch m ≤ n^8 := by rw [hm]; exact g.little.trans g.big
  have u := (r.massL g hp hq F L sep pos size A fewA).trans (r.discount g hm)
  have v := (r.massR g hp hq F L sep pos size B fewB).trans (r.discount g hm)
  refine (chance_add hp hq _ _).trans ((add_le_add u v).trans_eq ?_)
  rw [← add_div,one_add_one_eq_two]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Split failures into a short list and a small set of positions -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

open Amplify

/-- The panel test fails given the earlier pivot panels in `T`. -/
@[expose] def trip (P : FoldLayout j e f l) (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (p : X → ℝ) (T : Finset R) (i : R) (x : X) :=
  ¬ ready (pass P word row F p x) T i

omit [Fintype R] [Fintype I] [LinearOrder I] in
theorem trip_iff (P : FoldLayout j e f l) (word : R → I) (row : R → Cuts.State (deg j))
    (F : X → I → Word n) (p : X → ℝ) (T : Finset R) (i : R) (x : X) :
    trip P word row F p T i x ↔ ¬ panelPass p
      (readPanels P word row F T (disclose P word row F T x) (before T i)) P
      (fun y => F y (word i)) x (row i) := by
  rw [readPanels_eq _ _ _ _ T (before T i) (filter_subset _ _)]
  unfold trip ready pass rowChecks
  rw [Fintype.card_fin]
  unfold steps markTest panelPass
  dsimp only
  apply not_congr
  apply and_congr
  · apply Iff.of_eq
    apply congrArg (fun U => labelCap p U
      (fun y b => (P.panel (bundleCount (deg j)) (row i) (F y (word i)) b).1)
      (bundleBound (bundleCount (deg j)) e) x)
    ext y
    simp only [mem_filter]
    rfl
  apply Iff.of_eq
  apply congrArg (fun U => labelCap p U
    (fun y b => (P.panel (bundleCount (deg j)) (row i) (F y (word i)) b).2)
    (bundleBound (bundleCount (deg j)) (2*f*l)) x)
  ext y
  simp only [mem_filter]
  rfl

theorem threshold_count {n a c T : ℕ} (g : IndexRange n a)
    (ht : T ≤ n) (u : c < pivotCount a h) (cap : h ≤ n^3) :
    (c+1)*T*(2*exceptions a) ≤ rowLimit n a := by
  have hn := g.large
  have k := Nat.div_le_self h a
  unfold pivotCount at u
  have a1 : c+1 ≤ n^4 := by
    have lt := Nat.pow_lt_pow_right (show 1 < n by omega) (by decide : 3 < 4)
    omega
  unfold rowLimit
  rw [← mul_assoc]
  refine Nat.mul_le_mul_right _ ((Nat.mul_le_mul (Nat.mul_le_mul a1 ht)
    (show 2 ≤ n by omega)).trans ?_)
  rw [← pow_succ,← pow_succ]
  exact Nat.pow_le_pow_right (by omega) (by decide)

end PolylogExtractors.Mosaic.Joint

end

/-! ## A single disclosure for all the exceptional labels along a pivot list -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

open Amplify

/-- The panel test fails and the assigned word is absent from its list. -/
@[expose] def unlisted (P : FoldLayout j e f l) (word : R → I)
    (row : R → Cuts.State (deg j)) (F : X → I → Word n) (p : X → ℝ) (T : Finset R)
    (W : Panels T j e f l → R → Finset (Word n)) (i : R) (x : X) :=
  trip P word row F p T i x ∧ F x (word i) ∉ W (disclose P word row F T x) i

/-- Bounded lists indexed by pivot panels leave at most `rowLimit` failing rows uncovered. -/
structure Report (P : FoldLayout j e f l) (word : R → I)
    (row : R → Cuts.State (deg j)) (F : X → I → Word n) (p : X → ℝ) (T : Finset R) where
  /-- Candidate words for each row given the disclosed pivot panels. -/
  names : Panels T j e f l → R → Finset (Word n)
  cost : ∀ z i, (names z i).card ≤ 2^(panelBits (deg j) e f l + 1)
  sparse : ∀ x, (univ.filter fun i => unlisted P word row F p T names i x).card ≤ rowLimit n (deg j)

omit [LinearOrder I] in
theorem Regime.report (r : Regime P M n s) (g : Margins n (deg j) s (Fintype.card I) h)
    (hp : Source p 0) (F : X → I → Word n)
    (sep : ∀ i k, word i = word k → row i = row k → i = k)
    (T : Finset R) (small : T.card < pivotCount (deg j) h) :
    Nonempty (Report P word row F p T) := by
  let V (z : Panels T j e f l) (U : Finset R) := readPanels P word row F T z U
  choose W cost key using fun z U (i : I) => r.panel_list hp (V z U) (fun x => F x i)
  refine ⟨fun z i => W z (before T i) (word i),fun z i => cost _ _ _,?_⟩
  intro x
  let z := disclose P word row F T x
  let D (U : Finset R) (i : I) := univ.filter fun k =>
    ¬ panelPass p (V z U) P (fun y => F y i) x k
  let E (U : Finset R) (i : I) := if F x i ∈ W z U i then ∅ else D U i
  have few (U : Finset R) (i : I) : (E U i).card ≤ 2*exceptions (deg j) := by
    unfold E
    split
    · simp
    next hn => exact le_of_not_gt (mt (key z U i x) hn)
  refine le_trans (fibre_count word row sep T _ E few ?_)
    (threshold_count g.index g.labels small g.cap)
  rintro i ⟨ht,hn⟩
  have ne : F x (word i) ∉ W z (before T i) (word i) := hn
  rw [show E (before T i) (word i) = _ from ite_eq_right ne]
  exact mem_filter.mpr ⟨mem_univ _,(trip_iff P word row F p T i x).mp ht⟩

end PolylogExtractors.Mosaic.Joint

end
