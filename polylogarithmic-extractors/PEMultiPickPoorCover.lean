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

abbrev Sample (j e f l : ℕ) :=
  {g : Finset (Cuts.State (deg j) × Site e f l) // g.card ≤ 20*deg j}

abbrev Transcript (S : Finset R) (j e f l : ℕ) :=
  S → Panel j e f l × Sample j e f l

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

@[expose] def transcript (P : FoldLayout j e f l) (word : R → I)
    (row : R → Cuts.State (deg j)) (F : X → I → Word n)
    (x : X) (ω : R → Finset (Cuts.State (deg j))) (ok : nice S (deg j) ω) :
    Transcript S j e f l :=
  fun i => (panelView P word row F x i.val,
    ⟨graphOf (ω i.val) (fun k => P.cell k (F x (word i.val))),
      (graphOf_card _ _).trans (ok.1 _ i.property)⟩)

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

@[expose] def padValue (S : Finset R) (z : S → A) (i : R) :=
  if hi : i ∈ S then z ⟨i,hi⟩ else 0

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
