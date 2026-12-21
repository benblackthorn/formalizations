module

/- Adapted from OpenAI Math (Apache-2.0), d8a83e95f. Changes listed in PROVENANCE.md. -/

public import OAITensorDiagonalFinal
public import OAITensorDiagonalPhaseBRows

import OAITensorDiagonalBound
import OAITensorDiagonalSoupCalculus
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Finite.Sum

/-!
# Second cut of the tensor diagonal: assembling the smaller soup

The public coordinates, gate dimensions and volume check are
global. The root count check is local to a key. All remaining checks
are local to a worker, i.e. key and packet count.

This file constructs the output soup `Stage.output`, and proves
its value is exactly the sum of compressed bundle values. The
re-indexing lemma is `Jobs.Faithful.tally`: the heart here is the
iff for validity at each aggregate (`aggregate_valid`) and the
ability to read out a kit execution from each nonempty worker fiber
of a valid output multiset (`localize`, using `Rows`).

The second half checks fast local description of this smaller soup.
We finally deduce phase B from `HasCompression`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

/-! ### Row statistics -/

private theorem total_at {X C : Type} (q : X → C → ℤ) (m : Multiset X) (c : C) :
    Jobs.total q m c = Jobs.total (fun r => q r c) m := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [Jobs.total, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]

private theorem total_mix {X : Type} (p q : X → ℤ) (a : ℤ) (m : Multiset X) :
    Jobs.total (fun r => p r + a * q r) m = Jobs.total p m + a * Jobs.total q m := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp [Jobs.total, Multiset.sum_tab, Finset.mul_sum]

namespace Stage

variable {s : Scale} {A : Starter s} (E : Stage A)

/-- Posts the signed packet amount at its public coordinate
for an anchor row and gives zero otherwise. -/
def post (r : E.Row) : A.Public → ℤ :=
  if E.Anchor (E.tile r) then postAt (E.packet r).1 (E.packet r).2.val else 0

/-- Returns one for a row with an anchor tile and zero otherwise. -/
def unitCharge (r : E.Row) : ℤ :=
  if E.Anchor (E.tile r) then 1 else 0

/-- Gives the charge vector of a tile's record in its kit. -/
def fee (t : E.Tile) := (E.kit t.1).charge t.2

/-- Returns the integer weight of the kit record carried by a tile. -/
@[expose]
def score (t : E.Tile) := (E.kit t.1).wt t.2

/-- Adds the tile's fee at dimension `d` to `a` times the row's posting at `A.hot`. -/
def mix (r : E.Row) (d : E.C.D) (a : ℤ) :=
  E.fee (E.tile r) d + a * E.post r A.hot

/-- Sums the row multisets emitted by the chosen state of each job in a profile. -/
abbrev aggregate := Jobs.aggregate E.emit

variable (p : A.Profile) (v : Jobs.Choices E.State p)

theorem total_post (c : A.Public) :
    Jobs.total (fun r => E.post r c) (E.aggregate p v) = A.net p c := by
  rw [← total_at, aggregate, Jobs.aggregate, map_sum]
  refine congrFun (Finset.sum_congr rfl fun j _ => ?_) c
  exact E.anchor_sum _ (v j) (fun a => postAt a.1 a.2.val)

theorem total_unit :
    Jobs.total E.unitCharge (E.aggregate p v) = (Capsule.volume p : ℤ) := by
  rw [aggregate, Jobs.aggregate, map_sum, Capsule.volume, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa [Capsule.length] using! E.anchor_sum _ (v j) (fun _ => (1:ℤ))

theorem total_fee :
    Jobs.total (fun r => E.fee (E.tile r)) (E.aggregate p v) = E.cost p v := by
  rw [aggregate, Jobs.aggregate, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (((v j).rows.map _).map _).sum = _
  rw [Multiset.map_map]
  rfl

theorem total_blend (d : E.C.D) (a : ℤ) :
    Jobs.total (fun r => E.mix r d a) (E.aggregate p v) =
      E.cost p v d + a * A.temperature p := by
  unfold mix
  rw [total_mix, total_post, ← total_at, total_fee]
  rfl

/-! ### The soup -/

local instance colorFinite : Finite E.Color := by
  let aux (n) : Finite (E.kit n).K := (E.C.tiny n).finiteKey
  exact inferInstance

/-- The type of global charge indices, with `none` for
volume and `some d` for gate dimension `d`. -/
abbrev Small := Option E.C.D
/-- The disjoint sum of public, global charge, key, and worker-local coordinate types. -/
abbrev Coord := A.Public ⊕ E.Small ⊕ A.Key ⊕ (A.Worker × E.Local)

/-- Uses the row's unit charge at `none` and its mixed charge with the gate slope at `some d`. -/
def tax (r : E.Row) (d : E.Small) : ℤ :=
  d.elim (E.unitCharge r) (fun a => E.mix r a (E.gate.slope a))

/-- Returns the negative quota at `none` and the negative gate limit at `some d`. -/
def offset (d : E.Small) : ℤ :=
  - d.elim (quota s : ℤ) E.gate.limit

/-- Posts the tile's root indicator at the row's key and gives zero at other keys. -/
def perKey (r : E.Row) := postAt (E.key r) (E.root (E.tile r))

/-- Gives the row's local charge when the worker matches its tag and zero otherwise. -/
def perWorker (r : E.Row) (u : A.Worker × E.Local) :=
  if u.1 = E.tag r then E.check r u.2 else 0

/-- The output rows are the decorated kit records.

Charge components:
* packets posted into the original public coordinates;
* grammar acceptance plus one volume coordinate, with constant offsets supplied
  at the exterior;
* key uniqueness via root count (threshold 1);
* per-worker check charges from `Rows` (threshold zero).

The output exponent adds the packet contribution to the kit fee exponent. -/
abbrev output : Soup s where
  Row := E.Row
  Coord := E.Coord
  Key := A.Key
  key := E.key
  cap := volume s * s.B 1
  charge r := Sum.elim (E.post r)
    (Sum.elim (E.tax r) (Sum.elim (E.perKey r) (E.perWorker r)))
  extCharge a b := Sum.elim (A.publicExt a b) (Sum.elim (once s E.offset a) 0)
  threshold := Sum.elim A.publicThreshold (Sum.elim (fun _ => false)
    (Sum.elim (fun _ => true) (fun _ => false)))
  exp r := E.mix r E.gate.τ 1
  weight r := E.score (E.tile r)
  weight_bound r := (E.kit _).cheap (E.tile r).2

theorem small : E.output.SmallB := by
  change volume s * s.B 1 ≤ _
  exact Bound.le s (.mul (.mul .processors (.block (peak - gap / 2))) (.block 1))
    (.mul .processors (.block (peak - gap / 10))) rfl

/-- Requires each coordinate's row charges plus exterior charges
from the input to sum to at most its threshold. -/
def ChargesOK (x : s.Input) (m : Multiset E.Row) :=
  ∀ c, E.output.charges m c + ∑ a, E.output.extCharge a (x a) c ≤
    (E.output.threshold c).toNat

theorem charges_iff (x : s.Input) (m : Multiset E.Row) :
    E.ChargesOK x m ↔
      (∀ c, Jobs.total (fun r => E.post r c) m + ∑ a, A.publicExt a (x a) c ≤
        (A.publicThreshold c).toNat) ∧
      (∀ d, Jobs.total (fun r => E.tax r d) m + E.offset d ≤ 0) ∧
      (∀ k, Jobs.total (fun r => E.perKey r k) m ≤ 1) ∧
      ∀ u, Jobs.total (fun r => E.perWorker r u) m ≤ 0 := by
  change (∀ c, Jobs.total E.output.charge m c + _ ≤ _) ↔ _
  simp_rw [total_at]
  simp only [Coord, Sum.forall, Sum.elim_inl, Sum.elim_inr, sum_once, Pi.zero_apply,
    Finset.sum_const_zero, add_zero]
  rfl

theorem total_worker (m : Multiset E.Row) (w : A.Worker) (c : E.Local) :
    Jobs.total (fun r => E.perWorker r (w, c)) m =
      Jobs.total (fun r => E.check r c) (Jobs.fiber E.tag m w) := by
  simp only [Jobs.total, Jobs.fiber, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sum_filter_post]
  simp only [perWorker, eq_comm (a := w)]
  congr 2
  funext r; split_ifs <;> rfl

private theorem roots_fiber (m : Multiset E.Row) (w : A.Worker) :
    E.roots (Jobs.fiber E.tag m w) ≤ Jobs.total (fun r => E.perKey r w.1) m := by
  simp only [roots, Jobs.total, Jobs.fiber, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sum_filter_post]
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [Multiset.map_tab, Multiset.sum_tab, perKey, postAt_apply]
  refine Finset.sum_le_sum fun a _ => ?_
  split
  · rename_i h; subst w; simp [tag]
  · split
    · exact E.root_nonneg _
    · exact le_rfl

theorem localize (x : s.Input) (m : Multiset E.Row) (h : E.output.Valid x m)
    (w : A.Worker) (hne : Jobs.fiber E.tag m w ≠ 0) :
    ∃ j, A.worker j = w ∧ ∃ v, E.emit j v = Jobs.fiber E.tag m w := by
  obtain ⟨_, _, hk, hw⟩ := (E.charges_iff x m).mp h.charges
  exact E.decode w _ hne (fun _ hr => ((Jobs.mem_fiber _).mp hr).2)
    ((E.roots_fiber ..).trans (hk _))
    (fun c => (E.total_worker m w c) ▸ hw (w, c))

/-! ### Validity of an aggregate -/

theorem worker_checks (hd : Jobs.Distinct A.worker p) (u : A.Worker × E.Local) :
    Jobs.total (fun r => E.perWorker r u) (E.aggregate p v) ≤ 0 := by
  rcases u with ⟨w, c⟩
  rw [total_worker]
  by_cases h : ∃ j : p, A.worker j.val = w
  · obtain ⟨j, rfl⟩ := h
    rw [aggregate, E.faithful.read hd]
    exact E.good_emit _ _ _
  · rw [aggregate, E.faithful.read_miss _ _ _ (not_exists.mp h), map_zero]

private theorem key_job (k : A.Key) (j : A.Job) (t : E.State j) :
    Jobs.total (fun r => E.perKey r k) (E.emit j t) =
      if k = j.key then 1 else 0 := by
  obtain ⟨V, _, f, hf⟩ := Multiset.exists_tab (E.emit j t)
  have hk (a : V) : E.key (f a) = j.key :=
    congrArg Prod.fst (E.emit_tagged j t _ (hf ▸ Multiset.mem_tab.mpr ⟨a, rfl⟩))
  rw [← E.roots_emit j t, ← hf]
  simp only [roots, Jobs.total, AddMonoidHom.coe_mk, ZeroHom.coe_mk, perKey,
    Multiset.map_tab, Multiset.sum_tab, postAt_apply, hk]
  split <;> simp_all

theorem key_checks :
    (∀ k, Jobs.total (fun r => E.perKey r k) (E.aggregate p v) ≤ 1) ↔
      Jobs.Distinct Capsule.key p := by
  simp only [aggregate, Jobs.aggregate, map_sum, key_job, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_le_one,
    Finset.card_le_one_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h _ _ e => h _ rfl e, fun h _ _ _ e f => h (e.symm.trans f)⟩

theorem tax_checks :
    (∀ d, Jobs.total (fun r => E.tax r d) (E.aggregate p v) + E.offset d ≤ 0) ↔
      Capsule.volume p ≤ quota s ∧ E.Accept p v := by
  simp only [Small, Option.forall, tax, offset, Option.elim_none, Option.elim_some,
    total_unit, total_blend, ← sub_eq_add_neg, sub_nonpos, Int.ofNat_le]
  rfl

theorem aggregate_charges (x : s.Input) (hd : Jobs.Distinct A.worker p) :
    E.ChargesOK x (E.aggregate p v) ↔ A.Allowed x p ∧ E.Accept p v := by
  rw [charges_iff, key_checks, tax_checks]
  simp_rw [total_post]
  exact ⟨fun ⟨a, ⟨vol, h⟩, d, _⟩ => ⟨⟨d, vol, a⟩, h⟩, fun ⟨hp, h⟩ =>
    ⟨hp.admits, ⟨hp.volume, h⟩, hp.distinct, E.worker_checks _ _ hd⟩⟩

theorem aggregate_size :
    (E.aggregate p v).card = ∑ j : p, (v j).rows.card := by
  simp [aggregate, Jobs.aggregate, Multiset.card_sum, emit]

theorem aggregate_exponent :
    E.output.exponent (E.aggregate p v) = E.exponent p v :=
  (E.total_blend p v _ _).trans (by rw [one_mul, add_comm]; rfl)

/-- Exact public validity at output = profile validity and gate acceptance.
In particular the bounds from compression give size and exponent
bounds, *conditional* on the RHS. -/
theorem aggregate_valid (x : s.Input) (hd : Jobs.Distinct A.worker p) :
    E.output.Valid x (E.aggregate p v) ↔ A.Allowed x p ∧ E.Accept p v := by
  refine ⟨fun hv => (E.aggregate_charges p v x hd).mp hv.charges, fun h => ?_⟩
  obtain ⟨hs, hl, hu⟩ := E.bounds h.1 h.2
  exact ⟨(E.aggregate_size p v).trans_le hs,
    hl.trans_eq (E.aggregate_exponent p v).symm,
    (E.aggregate_exponent p v).trans_le hu,
    (E.aggregate_charges p v x hd).mpr h⟩

theorem aggregate_term :
    E.output.term (E.aggregate p v) = E.term p v := by
  rw [Soup.term, aggregate_exponent, aggregate, Jobs.aggregate,
      Starter.weights_sum, term]
  refine congrArg (_ * ·) (congrArg Int.cast (Finset.prod_congr rfl fun j _ => ?_))
  rw [Soup.weights, emit, Multiset.map_map]
  rfl

/-- Reassembly, exactly. -/
theorem value_eq (x : s.Input) :
    E.output.val x = E.value x := by
  refine (E.faithful.tally _ _ (A.Allowed x) E.Accept (E.localize x)
    (fun p h _ _ e => h.distinct (congrArg Prod.fst e))
    (fun p hd v => E.aggregate_valid p v x hd)).trans ?_
  refine finsum_congr fun p => ?_
  rw [bundle_eq]
  exact finsum_congr fun _ => E.aggregate_term _ _

/-! ## Output complexity

Index is *very numerous*, but has very-short encoding; the same
for tiles, colors and local token queries. The key and packet, on
the other hand, may use bit strings much longer than the fan-in
budget, but they interact simply with the local fields.
-/

open Codec

/-- Combines the key, tile, and packet codecs in that order for raw rows. -/
abbrev rawCodec : Codec E.Raw :=
  (A.data.key.prod (tiny E.Tile)).prod A.packetCodec

/-- Restricts the raw row codec to `E.Allowed`, where each
non-anchor tile carries a blank packet. -/
abbrev rowCodec : Codec E.Row := E.rawCodec.subtype E.Allowed

/-- Pairs the key codec with the codec for a worker's packet count index. -/
abbrev workerCodec (A : Starter s) := A.data.key.prod (tiny (Index s))

/-- Encodes a local coordinate as either a pair of colors
or a packet count index paired with a query. -/
abbrev localCodec : Codec E.Local :=
  ((tiny E.Color).prod (tiny E.Color)).sum
    ((tiny (Index s)).prod (tiny (Query s)))

/-- Combines the public, `E.Small`, and key codecs with
the product of the worker and local codecs. -/
abbrev coordCodec : Codec E.Coord :=
  A.publicCodec.sum ((tiny E.Small).sum
    (A.data.key.sum ((workerCodec A).prod E.localCodec)))

private theorem short {X : Type} [Finite X]
    (h : Nat.card X ≤ 2 ^ s.B 20000) :
    (tiny X).Fast s.gateWidth (s.B 21000) := by
  have hlen : Nat.clog 2 (Nat.card X) ≤ s.B 20000 :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr h
  exact (fast_tiny _).mono (
    Bound.le s (.mul (.add (.ofLe hlen (.block 20000)) (.lit 3)) (.lit 3)) (.block 21000) rfl)

private theorem short_sigma {F : Index s → Type} [∀ n, Finite (F n)]
    (h : ∀ n, Nat.card (F n) ≤ 2 ^ s.B 10100) :
    Nat.card (Sigma F) ≤ 2 ^ s.B 20000 := by
  rw [Nat.card_sigma]
  refine (Finset.sum_le_sum (fun n _ => h n)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact Bound.le s (.logMul (.logBlock (10^960)) (.exp (.block 10100))) (.exp (.block 20000)) rfl

private theorem tile_fast : (tiny E.Tile).Fast s.gateWidth (s.B 21000) :=
  short (short_sigma (fun n => (E.C.tiny n).records))

private theorem tile_len : (tiny E.Tile).len ≤ max 4 s.gateWidth := by
  exact Bound.le s (.ofLe E.tile_fast.len_le (.block 21000))
    (.ofGe (Nat.le_max_right _ _) (.block 30000)) rfl

private theorem small_card : Nat.card E.Small ≤ s.B 2 := by
  let := Fintype.ofFinite E.C.D
  rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]
  exact Bound.le s (.add (.ofLe E.C.dim (.block 1)) (.lit 1)) (.block 2) rfl

private theorem query_card : Fintype.card (Query s) ≤ s.B (10^240) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  exact Bound.le s (.mul (.block (10^230)) (.lit 2)) (.block (10^240)) rfl

private theorem widen : s.mesoWidth ≤ s.gateWidth := by exact s.B_mono (by decide)

private theorem coord_fast : E.coordCodec.Fast s.gateWidth (s.B (10^600)) := by
  have C : (tiny E.Color).Fast s.gateWidth (s.B 21000) := by
    let aux (n) : Finite (E.kit n).K := (E.C.tiny n).finiteKey
    exact short (short_sigma (fun n => (E.C.tiny n).alphabet))
  have I : (tiny (Index s)).Fast s.gateWidth (s.B 21000) :=
    short (by
      rw [Nat.card_fin]
      exact Bound.le s (.logBlock (10^960)) (.exp (.block 20000)) rfl)
  have D : (tiny E.Small).Fast s.gateWidth (s.B 21000) :=
    short (Bound.le s (.ofLe E.small_card (.logBlock 2)) (.exp (.block 20000)) rfl)
  have Q : (tiny (Query s)).Fast s.gateWidth (s.B 21000) :=
    short (by
      rw [Nat.card_eq_fintype_card]
      exact Bound.le s (.ofLe (query_card (s := s)) (.logBlock (10^240))) (.exp (.block 20000)) rfl)
  have L := (C.prod C).sum (I.prod Q)
  have K := A.data.key_fast.widen widen
  have shortPair : Bound.Estimate s false true (s.B 21000 + s.B 21000 + 1) _ :=
    .add (.add (.block 21000) (.block 21000)) (.lit 1)
  have localLen : Bound.Estimate s false true (3 * ((s.B 21000 + s.B 21000 + 1) +
      (s.B 21000 + s.B 21000 + 1)) + 5) _ :=
    .add (.mul (.lit 3) (.add shortPair shortPair)) (.lit 5)
  exact ((A.public_fast.widen widen).sum (D.sum (K.sum ((K.prod I).prod L)))).mono (
    Bound.le s
      (.add
        (.mul (.lit 3)
          (.add (.block (10^210))
            (.add
              (.mul (.lit 3)
                (.add (.block 21000)
                  (.add
                    (.mul (.lit 3)
                      (.add (.block (10^200))
                        (.add (.add (.add (.add (.block (10^200)) (.block 21000)) (.lit 1))
                          localLen) (.lit 1)))) (.lit 5)))) (.lit 5)))) (.lit 5))
      (.block (10^600)) rfl)

private theorem threshold_easy :
    Bit s.gateWidth E.coordCodec.src (s.B (10^600)) E.output.threshold := by
  exact (((A.data.threshold_easy.widen widen).sumElim (.const (k := 0) _)).sumElim
    ((Bit.const (k := 0) _).sumElim
      ((Bit.const (k := 0) _).sumElim (.const (k := 0) _)))).mono (
        Bound.le s
          (.add
            (.add (.add (.add (.block (10^200)) (.lit 0)) (.lit 1))
              (.add (.add (.lit 0) (.add (.lit 0) (.lit 1))) (.lit 1))) (.lit 1)) (.block (10^600))
          rfl)

private theorem row_fast : E.rowCodec.Fast s.gateWidth (s.B (10^600)) := by
  have F := ((A.data.key_fast.widen widen).prod E.tile_fast).prod (A.packet_fast.widen widen)
  have h := Easy.id (w := s.gateWidth) (k := 0) E.rawCodec
  refine (F.subtype (((h.fst.snd.gate_test E.tile_len E.Anchor).not).imp
    (h.snd.eq_const A.blank))).mono ?_
  rw [Nat.mul_zero]
  exact Bound.le s
    (.add
      (.add
        (.add (.add (.add (.add (.block (10^200)) (.block 21000)) (.lit 1)) (.block (10^225)))
          (.lit 1))
        (.add
          (.add (.add (.lit 1) (.lit 1))
            (.mul (.ofLe A.packet_fast.len_le (.block (10^225))) (.lit 2))) (.lit 1))) (.lit 1))
    (.block (10^600)) rfl

private theorem key_easy {k} : A.data.key.Easy s.gateWidth E.rowCodec.src k E.key :=
  (Easy.id E.rowCodec).val.fst.fst

private theorem packet_easy {k} : A.packetCodec.Easy s.gateWidth E.rowCodec.src k E.packet :=
  (Easy.id E.rowCodec).val.snd

private theorem tile_easy : (tiny E.Tile).Easy s.gateWidth E.rowCodec.src 0 E.tile :=
  (Easy.id E.rowCodec).val.fst.snd

private theorem anchor_easy :
    Test s.gateWidth E.rowCodec.src 1 (fun r => E.Anchor (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_test E.tile_len E.Anchor

private theorem any_tile {X : Type} {c : Codec X} (f : E.Tile → X) :
    c.Easy s.gateWidth E.rowCodec.src 1 (fun r => f (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_easy (d := c) E.tile_len f

private theorem any_amount (f : E.Tile → ℤ) :
    Digits s.gateWidth E.rowCodec.src 1 (fun r => f (E.tile r)) := by
  simpa only [Nat.mul_zero] using E.tile_easy.gate_digits E.tile_len f

/-! ### Gate fees -/

private theorem post_emits :
    A.publicCodec.Emits s.gateWidth E.rowCodec.src (s.B (10^250)) E.post :=
  (Emits.ite E.anchor_easy (A.posting E.packet_easy) (Emits.zero (k := 0))).mono
    (
      Bound.le s (.add (.add (.add (.lit 1) (.block (10^220))) (.lit 0)) (.lit 1)) (.block (10^250))
        rfl)

private theorem mix_fast (d : E.C.D) {a : ℤ} (ha : |a| ≤ 1) :
    Digits s.gateWidth E.rowCodec.src (s.B (10^300)) (fun r => E.mix r d a) ∧
      ∀ r, (E.mix r d a).natAbs ≤ 2 ^ s.B (10^270) := by
  have hm (r : E.Row) : (a * E.post r A.hot).natAbs ≤ 2 ^ s.B (10^260) := by
    have : a.natAbs ≤ 1 := by simpa [← Int.ofNat_le]
    rw [Int.natAbs_mul]
    exact Bound.le s
      (.logMul (.ofLe this (.logLit 1 0))
        (.ofLe (E.post_emits.bound_two r A.hot) (.exp (.add (.block (10^250)) (.block (10^250))))))
      (.exp (.block (10^260))) rfl
  have hf (t : E.Tile) : (E.fee t d).natAbs ≤ 2 ^ s.B 1 := by
    rw [← Int.ofNat_le, Int.natCast_natAbs, Int.natCast_pow]
    exact (E.C.tiny _).charge t.2 d
  have h (r) : (E.mix r d a).natAbs ≤ 2 ^ s.B (10^270) := by
    refine (Int.natAbs_add_le ..).trans ?_
    exact Bound.le s
      (.logAdd (.ofLe (hf (E.tile r)) (.exp (.block 1))) (.ofLe (hm r) (.exp (.block (10^260)))))
      (.exp (.block (10^270))) rfl
  have hp := E.post_emits.eval (Easy.const (k := 0) A.hot)
  refine ⟨((E.any_amount (E.fee · d)).add
    ((Digits.const (k := 0) a).mul hp _ hm) _ h).mono ?_, h⟩
  exact Bound.le s
    (.mul (.add (.block (10^270)) (.lit 2))
      (.add
        (.add (.lit 1)
          (.mul (.add (.block (10^260)) (.lit 2))
            (.add
              (.add (.lit 0)
                (.mul (.block (10^250))
                  (.mul (.add (.add (.block (10^250)) (.block (10^250))) (.lit 2))
                    (.add
                      (.add
                        (.mul (.ofLe A.public_fast.len_le (.block (10^210)))
                          (.add (.add (.lit 0) (.block (10^250))) (.lit 2))) (.block (10^250)))
                      (.lit 3))))) (.mul (.lit 3) (.add (.block (10^260)) (.lit 2)))))) (.lit 2)))
    (.block (10^300)) rfl

private theorem tax_emits :
    (tiny E.Small).Emits s.gateWidth E.rowCodec.src (s.B (10^300)) E.tax := by
  let := Fintype.ofFinite E.Small
  refine .dense ?_ ?_ ?_
  · rintro (_ | d)
    · exact (E.any_amount (fun t => if E.Anchor t then 1 else 0)).mono (s.B_pos _)
    · exact (E.mix_fast d (E.C.slope d)).1
  · rintro r (_ | d)
    · change (E.unitCharge r).natAbs ≤ _
      unfold unitCharge
      split
      · exact Nat.one_le_pow _ _ (by decide)
      · exact Nat.zero_le _
    · exact ((E.mix_fast d (E.C.slope d)).2 r).trans (
        Bound.le s (.exp (.block (10^270))) (.exp (.block (10^300))) rfl)
  · rw [← Nat.card_eq_fintype_card]
    exact E.small_card.trans (s.B_mono (by decide))

/-! ### Local checks -/

private theorem key_emits :
    A.data.key.Emits s.gateWidth E.rowCodec.src 1 E.perKey := by
  refine .single E.key_easy (E.any_amount E.root) ?_ le_rfl
  intro r
  unfold root
  split <;> decide

private theorem ballot_emits :
    (tiny (Query s)).Emits s.gateWidth E.rowCodec.src (s.B (10^250)) E.ballot := by
  refine .dense ?_ ?_ ((query_card (s := s)).trans (s.B_mono (by decide)))
  · intro q
    have hw := A.word_easy (E.key_easy (k := 0)) E.packet_easy q.1
    let f (p : E.Tile × Bool) :=
      (if E.position p.1 = some q.1 then vote q.2 (E.tileBit p.1) else 0)
        - if E.Anchor p.1 then vote q.2 p.2 else 0
    refine ((E.tile_easy.prod (easy_bool_iff.mpr hw)).gate_digits ?_ f).mono ?_
    · rw [len_prod, len_bool]
      exact Bound.le s (.add (.ofLe E.tile_fast.len_le (.block 21000)) (.lit 1))
        (.ofGe (Nat.le_max_right _ _) (.block 30000)) rfl
    · rw [Nat.mul_zero]
      exact Bound.le s (.lit 1) (.block (10^250)) rfl
  · intro r q
    refine le_trans ?_ (Nat.one_le_pow _ _ (by decide))
    unfold ballot vote
    split_ifs <;> decide

private theorem token_emits :
    ((tiny (Index s)).prod (tiny (Query s))).Emits
      s.gateWidth E.rowCodec.src (s.B (10^250)) E.token := by
  apply (E.ballot_emits.tag ((E.any_tile E.address).mono (s.B_pos _))).congr
  intro r q
  unfold token
  split <;> simp_all

private theorem check_emits :
    E.localCodec.Emits s.gateWidth E.rowCodec.src (s.B (10^260)) E.check := by
  refine ((emits_socketCharge (sock := E.socket ∘ E.tile)
    (fun p => E.any_tile (E.socket · p)) le_rfl).sumElim E.token_emits).mono ?_
  exact Bound.le s (.add (.mul (.lit 4) (.lit 2)) (.block (10^250))) (.block (10^260)) rfl

private theorem worker_emits :
    ((workerCodec A).prod E.localCodec).Emits s.gateWidth E.rowCodec.src
        (s.B (10^260)) E.perWorker := by
  apply (E.check_emits.tag (u := E.tag)
    ((E.key_easy.prod (E.any_tile Sigma.fst)).mono (s.B_pos _))).congr
  intro r u
  unfold perWorker
  split <;> simp_all

private theorem charge_emits :
    E.coordCodec.Emits s.gateWidth E.rowCodec.src (s.B (10^600)) E.output.charge :=
  (E.post_emits.sumElim (E.tax_emits.sumElim (E.key_emits.sumElim E.worker_emits))).mono
    (
      Bound.le s (.add (.block (10^250)) (.add (.block (10^300)) (.add (.lit 1) (.block (10^260)))))
        (.block (10^600)) rfl)

/-! ### Exterior charges -/

private theorem once_emits {X : Type} [Finite X] {c : Codec X} (f : X → ℤ)
    (hf : ∀ x, (f x).natAbs ≤ 2 ^ s.B (10^200))
    (hc : Nat.card X ≤ s.B 2) :
    c.Emits s.gateWidth (Soup.inputCodec s).src (s.B (10^220)) (fun p => once s f p.1) := by
  let := Fintype.ofFinite X
  have h : c.Emits s.gateWidth (Soup.inputCodec s).src (s.B (10^200)) (fun _ => f) :=
    .dense (fun _ => .const _) (fun _ => hf) (by
      rw [← Nat.card_eq_fintype_card]
      exact hc.trans (s.B_mono (by decide)))
  refine (Emits.ite ((Easy.id (k := 0) _).fst.eq_const _) h (Emits.zero (k := 0))).mono ?_
  rw [len_word, Nat.card_fin]
  exact Bound.le s
    (.add (.add (.add (.mul (.block 1000000) (.lit 2)) (.block (10^200))) (.lit 0)) (.lit 1))
    (.block (10^220)) rfl

private theorem ext_emits :
    E.coordCodec.Emits s.gateWidth (Soup.inputCodec s).src (s.B (10^600))
      (fun p => E.output.extCharge p.1 p.2) := by
  have hp (x) : (A.offsets x).natAbs ≤ 2 ^ s.B (10^200) := by
    rcases x with (_ | (_ | _))
    · rw [Starter.offsets, extra, Int.natAbs_neg, Int.natAbs_natCast]
      exact Bound.le s (.ofLe A.small.cap (.logMul .logProcessors (.logBlock (peak + 10^20))))
        (.exp (.block (10^200))) rfl
    · rw [Starter.offsets, extra, Int.natAbs_neg, Int.natAbs_natCast]
      exact Bound.le s (.logPow .logProcessors (.lit 2)) (.exp (.block (10^200))) rfl
    · exact Nat.zero_le _
  have hd (d) : (E.offset d).natAbs ≤ 2 ^ s.B (10^200) := by
    rw [offset, Int.natAbs_neg]
    cases d with
    | none =>
      rw [Option.elim_none, Int.natAbs_natCast]
      exact Bound.le s (.logMul (.logLit 3 2) (.logMul .logProcessors (.logBlock (peak - gap))))
        (.exp (.block (10^200))) rfl
    | some d =>
      have h : (E.gate.limit d).natAbs ≤ s.D := by
        rw [← Int.ofNat_le, Int.natCast_natAbs]; exact E.C.limit d
      exact h.trans (Bound.le s (.logPow .logProcessors (.lit 2)) (.exp (.block (10^200))) rfl)
  have hc : Nat.card Extra ≤ s.B 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_bool]
    exact Bound.le s (.lit 3) (.block 2) rfl
  exact (((A.data.ext_emits.widen widen).sumElim (once_emits _ hp hc)).sumElim
    ((once_emits _ hd E.small_card).sumElim (Emits.zero (k := 0)))).mono
    (
      Bound.le s (.add (.add (.block (10^200)) (.block (10^220))) (.add (.block (10^220)) (.lit 0)))
        (.block (10^600)) rfl)

theorem fast : E.output.FastB := by
  obtain ⟨he, hs⟩ := E.mix_fast E.gate.τ (a := 1) (by decide)
  exact ⟨{
    row := E.rowCodec
    key := A.data.key
    coord := E.coordCodec
    row_fast := E.row_fast
    key_fast := (A.data.key_fast.widen widen).mono (s.B_mono (by decide))
    coord_fast := E.coord_fast
    key_easy := E.key_easy
    threshold_easy := E.threshold_easy
    weight_easy := (E.any_amount E.score).mono (s.B_pos _)
    exp_small r := (hs r).trans (Bound.le s (.exp (.block (10^270))) (.exp (.block (10^600))) rfl)
    exp_easy := he.mono (s.B_mono (by decide))
    charge_emits := E.charge_emits
    ext_emits := E.ext_emits
  }⟩

end Stage

/-- Second cut completed. -/
theorem assemblyStep : CompressionImpliesPhaseB := by
  intro h
  obtain ⟨T, hT⟩ := Stage.obtain_stage h
  refine ⟨T, ?_⟩
  rintro s hs A small ⟨f⟩
  obtain ⟨E⟩ := hT s hs ⟨A, small, f⟩
  refine ⟨E.output, E.small, E.fast, fun x => ?_⟩
  rw [E.value_eq]
  exact E.value_near x

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
