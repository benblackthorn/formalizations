module

public import PEStaggerSizes

public section
noncomputable section

open PolylogExtractors.Cuts renaming State → LowPart

/-! # Folded projections with an arbitrary mark threshold -/

section

open Classical

namespace PolylogExtractors.Folded

open Tower Finset

variable {n j l u b h k : ℕ}

/-- The numerical index is the entire word of field coordinates. -/
@[expose] def project (j l u : ℕ) (s : Word (deg j)) (x : Word n) : Word (l*deg j) :=
  Vertex.folded j (level n) l u ((bits j).symm s) x

theorem project_add (j l u : ℕ) (s : Word (deg j)) (x y : Word n) :
    project j l u s (x+y) = project j l u s x + project j l u s y :=
  Vertex.folded_add _ _ _ _ _ _ _

/-- One program accepts variable input length, field, row count and stride. -/
theorem program {X : Type} {N n j l u : X → ℕ} {v : X → ℕ → ℕ}
    {s : (x : X) → Word (deg (j x))} {w : (x : X) → Word (n x)}
    (hn : Small N v n) (hj : Small N v (fun x => q (j x)))
    (hl : Small N v l) (hu : Small N v u)
    (hs : Program N v (fun x => number (s x))) (hw : Program N v (fun x => number (w x))) :
    Program N v (fun x => number (project (j x) (l x) (u x) (s x) (w x))) :=
  Program.folded hj hn.qLevel hl hu hn (Program.toField (j := j) hs) hw

/-- The interpolation count, output width and degree bound in integer units.
Here h counts sites, while b is a number of bits. -/
structure Budget (n j l u b h : ℕ) : Prop where
  positive : 0 < u
  width : u ≤ deg j
  room : deg j + b < u*l
  degree : u*l*2^u*q (level n) ≤ h

/-- Interpolate against every list at every field element. -/
theorem Budget.lists (a : Budget n j l u b h)
    (D : Word (deg j) → Finset (Word (l*deg j))) (hd : ∀ t, (D t).card ≤ 2^b) :
    (univ.filter fun x : Word n =>
      h < (univ.filter fun t => project j l u t x ∈ D t).card).card ≤ 2^(u*l) := by
  apply Vertex.folded_bound (bits j).symm (bits j).symm.injective D hd _
    (show n ≤ q (level n) from Nat.le_pow_clog (by decide) _) a.degree a.positive
  rw [TV.card, ← pow_add]
  exact Nat.pow_lt_pow_right (by decide) a.room

/-- The marginal mass at this site before selection exceeds `2^(-b)`. -/
@[expose] def mark {m e : ℕ} (μ : Word n → ℝ) (P : Word e → Word n → Word m)
    (b : ℕ) (x : Word n) (s : Word e) : Prop :=
  1/(2:ℝ)^b < marginalLaw μ (P s) (P s x)

/-- Sites marked by this particular input. -/
@[expose] def marks (j l u b : ℕ) (μ : Word n → ℝ) (x : Word n) :=
  univ.filter (mark μ (project j l u) b x)

theorem Budget.exceptions (a : Budget n j l u b h) {μ : Word n → ℝ} (p : Source μ k) :
    (univ.filter fun x => h < (marks j l u b μ x).card).card ≤ 2^(u*l) := by
  have t := a.lists (fun s => Net.heavy μ b (project j l u s)) fun _ => Net.short p _ _
  unfold marks mark
  simpa only [Net.heavy,mem_filter,mem_univ,true_and] using t

/-- Outside mass at most 2^(u*l-k) the input has at most h marked sites. -/
theorem Budget.exception (a : Budget n j l u b h) {μ : Word n → ℝ} (p : Source μ k) :
    (∑ x, if h < (marks j l u b μ x).card then μ x else 0) ≤ (2:ℝ)^(u*l)/2^k := by
  rw [← sum_filter]
  apply (sum_le_sum (fun x _ => p.2.2 x)).trans
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast a.exceptions p) (by positivity)

/-- The expected mark cost under a uniform, independent index. -/
theorem Budget.marked (a : Budget n j l u b h) (k : ℕ) :
    Readout.Marked (n := n) (project j l u) k b ((h:ℝ)/2^deg j + 2^(u*l)/2^k) :=
  Readout.marked_of_lists a.lists

theorem Budget.output (a : Budget n j l u b h) : u*l ≤ l*deg j := by
  rw [mul_comm u]
  exact Nat.mul_le_mul_left _ a.width

end PolylogExtractors.Folded

end

/-! ## Lifting lists from a truncated folded answer -/

section

namespace PolylogExtractors.Stagger
open Finset Tower
open Classical

variable {n m d j l u b k c : ℕ}

/-- An output prefix of length m is represented by all its completions. -/
@[expose] def completions (d : ℕ) (D : Finset (Word m)) :=
  univ.filter fun z : Word d => window m 0 z ∈ D

theorem completions_size (h : m ≤ d) (D : Finset (Word m)) :
    (completions d D).card = D.card * 2^(d-m) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [completions, card_filter, ← Equiv.sum_comp (Fin.appendEquiv m t),
    Fintype.sum_prod_type, Nat.add_sub_cancel_left]
  have e (x : Word m) (y : Word t) : window m 0 (Fin.appendEquiv m t (x,y)) = x :=
    Lengths.appended x y
  simp only [e, sum_const, card_univ, TV.card, smul_eq_mul, ← mul_sum]
  simp [mul_comm]

/-- First `m` bits of the folded projection at `s`, padded with zeros if needed. -/
@[expose] def condense (j l u m : ℕ) (s : Word (deg j)) (x : Word n) :=
  window m 0 (Folded.project j l u s x)

theorem condense_marked (h : m ≤ l*deg j)
    {t : ℕ} (a : Folded.Budget n j l u (b+(l*deg j-m)) t)
    (ht : 2^c * t ≤ 2^deg j) (hk : u*l + c ≤ k) :
    Readout.Marked (n := n) (condense j l u m) k b (2/(2:ℝ)^c) := by
  refine Readout.marked_of_lists_pow ?_ ht hk
  intro D hD
  have he (s) : (completions (l*deg j) (D s)).card ≤ 2^(b+(l*deg j-m)) := by
    rw [completions_size h, pow_add]
    exact Nat.mul_le_mul_right _ (hD s)
  refine le_trans (card_le_card ?_) (a.lists _ he)
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hx).2 (card_le_card ?_)⟩
  intro s hs
  exact mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2⟩⟩

end PolylogExtractors.Stagger

end

section

namespace PolylogExtractors.Stagger

variable {n m s e j : ℕ}
  (P : Word e → Word n → Word m) (E : Word s → Word m → Word j)

/-- The projection and the second read receive disjoint seed positions. -/
@[expose] def composed (z : Word (e+s)) (x : Word n) :=
  E (window s e z) (P (window e 0 z) x)

end PolylogExtractors.Stagger

end

/-! ## Interface to a uniform sampler of power-of-two offsets -/

section

namespace PolylogExtractors.Stagger

/-- Seeded choices of one `l`-bit fine offset per row. -/
abbrev Picker (bits : ℕ → ℕ → ℕ) :=
  ∀ l r, Word (bits l r) → Fin r → LowPart l

/-- The required uniform computation of the low part of one row. -/
@[expose] def ComputesOffsets {bits : ℕ → ℕ → ℕ} (pick : Picker bits) : Prop :=
  ∀ {X : Type} {n l r : X → ℕ} {v : X → ℕ → ℕ}
    {z : (x : X) → Word (bits (l x) (r x))} {i : (x : X) → Fin (r x)},
    Small n v l → Small n v (fun x => 2 ^ l x) → Small n v r →
    Small n v (fun x => (i x).val) → Program n v (fun x => number (z x)) →
    Program n v (fun x => (pick (l x) (r x) (z x) (i x)).val)

/-- Walk seed length for a cube start and 2^60 five-bit moves per row. -/
@[expose] def travel (l r : ℕ) := l*3+r*(2^60*5)

/-- For a uniform seed, the probability of at least `r/16` sparse hits is at most
    `2^(-b-6)`, allowing a later change of density by a factor of `2^b`. -/
@[expose] def SparseSampler {r l d : ℕ} (pick : Word d → Fin r → LowPart l) (b : ℕ) : Prop :=
  ∀ U : Fin r → Finset (LowPart l), (∀ i, 2^36 * (U i).card ≤ 2^l) →
    avg (fun z => if r ≤ 16 * ∑ i, (if pick z i ∈ U i then 1 else 0 : ℕ)
      then (1 : ℝ) else 0) ≤ 1 / 2^(b+6)

/-- For `l ≥ 36` and `v > 0`, the `SparseSampler` failure bound is `2^(-(256 * v + 6))`. -/
@[expose] def GoodOffsets (pick : Picker travel) : Prop :=
  ∀ l v, 36 ≤ l → 0 < v → SparseSampler (pick l (rowCount v)) (256*v)

end PolylogExtractors.Stagger

end

/-! ## Unpacking the table as a binary-linear map -/

section

namespace PolylogExtractors.Stagger

/-- Split the input into rows, then split each row into 512-bit letters. -/
@[expose] def unpackTable (r l M : ℕ) (x : Word (volume r l M)) : Table r l M :=
  fun i => Strip.unpack (Strip.unpack x i)

theorem unpackTable_inj (r l M : ℕ) : Function.Injective (unpackTable r l M) := by
  intro x y h
  refine (Walk.splitWords r ((M+4096*2^l)*512)).injective ?_
  funext i
  exact (Walk.splitWords (M+4096*2^l) 512).injective (congrFun h i)

variable {X : Type} {n r l M : X → ℕ} {v : X → ℕ → ℕ}

/-- Indexed extraction of one word in a computed block length. -/
theorem unpack_one {a b : X → ℕ} {i : (x : X) → Fin (a x)}
    {w : (x : X) → Word (a x*b x)}
    (hw : Program n v (fun x => number (w x))) (hb : Small n v b)
    (hi : Small n v (fun x => (i x).val)) :
    Program n v (fun x => number (Strip.unpack (w x) (i x))) :=
  (hw.extract hb (hb.mul hi)).agree fun x => congrArg number (Strip.block (w x) (i x)).symm

theorem unpackTable_program {i : (x : X) → Fin (r x)}
    {j : (x : X) → Slot (l x) (M x)}
    {w : (x : X) → Word (volume (r x) (l x) (M x))}
    (hw : Program n v (fun x => number (w x)))
    (hm : Small n v M) (ha : Small n v (fun x => 2^l x))
    (hi : Small n v (fun x => (i x).val)) (hj : Small n v (fun x => (j x).val)) :
    Program n v (fun x => number (unpackTable (r x) (l x) (M x) (w x) (i x) (j x))) := by
  have hb := (hm.add ((Small.const 4096).mul ha)).mul (.const 512)
  have hu := unpack_one (i := i) (w := w) hw hb hi
  exact unpack_one (i := j) (w := fun x => Strip.unpack (w x) (i x)) hu (.const 512) hj

theorem highParts_program {i : (x : X) → Fin (r x)} {z : (x : X) → Word (r x*12)}
    (hz : Program n v (fun x => number (z x))) (hi : Small n v (fun x => (i x).val)) :
    Small n v (fun x => (highParts (r x) (z x) (i x)).val) :=
  ⟨unpack_one (i := i) (w := z) hz (.const 12) hi,
    (Bounded.const (n := n) 4096).of_le fun _ => (Fin.isLt _).le⟩

end PolylogExtractors.Stagger

end

section

namespace PolylogExtractors.Stagger
open Readout Tower

variable {X : Type} {m r : X → ℕ} {f : X → ℕ → ℕ}

theorem hashBits_small (h : Small m f r) : Small m f (fun x => hashBits (r x)) := by
  have e := (h.mul (.const 512)).qLevel.degree
  exact e.add e

theorem hashColumn_program {z : (x : X) → Word (hashBits (r x))}
    {u : (x : X) → Fin (r x) → Letter} (h : Small m f r)
    (hz : Program m f (fun x => number (z x)))
    (hu : Program (fun i : Steps r => m i.1) (Program.indexed f r)
      (fun i => number (u i.1 i.2))) :
    Program m f (fun x => number (hashColumn (r x) (z x) (u x))) := by
  have l := h.mul (.const 512)
  exact Program.leaf (j := fun x => level (r x*512)) (r := z)
    (y := fun x => Strip.pack (u x)) l.qLevel (h.mul (.const 128)) l hz
      (Program.pack (x := u) h (.const 512) hu)

end PolylogExtractors.Stagger

end

/-! ## Program for the high parts, selected indices and nested packing -/

section

namespace PolylogExtractors.Stagger

variable {X : Type} {n r l M : X → ℕ} {v : X → ℕ → ℕ}
  {bits : ℕ → ℕ → ℕ} {pick : Picker bits}

theorem tableDatum_program (spec : ComputesOffsets pick)
    (hr : Small n v r) (hl : Small n v l) (ha : Small n v (fun x => 2^l x))
    (hm : Small n v M)
    {j : (x : X) → Fin (M x)} (hj : Small n v (fun x => (j x).val))
    {i : (x : X) → Fin (r x)} (hi : Small n v (fun x => (i x).val))
    {z : (x : X) → Word (r x * 12)}
    {c : (x : X) → Word (bits (l x) (r x))}
    {w : (x : X) → Word (volume (r x) (l x) (M x))}
    (hz : Program n v (fun x => number (z x)))
    (hc : Program n v (fun x => number (c x)))
    (hw : Program n v (fun x => number (w x))) :
    Program n v (fun x => number
      ((tableDraw (M x) (pick (l x) (r x))).column (j x)
        (unpackTable (r x) (l x) (M x) (w x),highParts (r x) (z x),c x) (i x))) := by
  let low := fun x => pick (l x) (r x) (c x) (i x)
  let high := fun x => highParts (r x) (z x) (i x)
  have hh := highParts_program (i := i) (z := z) hz hi
  have hv : Small n v (fun x => (low x).val) :=
    ⟨spec (z := c) (i := i) hl ha hr hi hc, ha.b.of_le fun x => (low x).isLt.le⟩
  exact unpackTable_program (i := i) (j := fun x => location (j x) (high x) (low x))
    (w := w) hw hm ha hi ((hj.add (hh.mul ha)).add hv)

theorem tableBody_program (spec : ComputesOffsets pick)
    (hr : Small n v r) (hl : Small n v l) (ha : Small n v (fun x => 2^l x))
    (hm : Small n v M)
    {j : (x : X) → Fin (M x)} (hj : Small n v (fun x => (j x).val))
    {z : (x : X) → Word (r x * 12)}
    {c : (x : X) → Word (bits (l x) (r x))}
    {s : (x : X) → Word (hashBits (r x))}
    {w : (x : X) → Word (volume (r x) (l x) (M x))}
    (hz : Program n v (fun x => number (z x)))
    (hc : Program n v (fun x => number (c x)))
    (hs : Program n v (fun x => number (s x)))
    (hw : Program n v (fun x => number (w x))) :
    Program n v (fun x => number (hashColumn (r x) (s x)
      ((tableDraw (M x) (pick (l x) (r x))).column (j x)
        (unpackTable (r x) (l x) (M x) (w x),highParts (r x) (z x),c x)))) :=
  hashColumn_program (z := s) (u := fun x =>
    (tableDraw (M x) (pick (l x) (r x))).column (j x)
      (unpackTable (r x) (l x) (M x) (w x),highParts (r x) (z x),c x)) hr hs
      (tableDatum_program spec (hr.ix r) (hl.ix r) (ha.ix r) (hm.ix r)
        (j := fun x => j x.1) (hj.ix r) (i := fun x => x.2) hr.index
        (z := fun x => z x.1) (c := fun x => c x.1) (w := fun x => w x.1)
        (hz.ix r) (hc.ix r) (hw.ix r))

end PolylogExtractors.Stagger

end

/-! ## The table kernel on packed register inputs -/

section

namespace PolylogExtractors.Stagger

variable {X : Type} {n r l M : X → ℕ} {v : X → ℕ → ℕ}
  {bits : ℕ → ℕ → ℕ} {pick : Picker bits}

theorem tableBits_small {d : X → ℕ} (hr : Small n v r) (hd : Small n v d) :
    Small n v (fun x => tableBits (r x) (d x)) :=
  ((hr.mul (.const 12)).add hd).add (hashBits_small hr)

theorem tableRead_program (spec : ComputesOffsets pick)
    (hr : Small n v r) (hl : Small n v l) (ha : Small n v (fun x => 2^l x))
    (hm : Small n v M) (hd : Small n v (fun x => bits (l x) (r x)))
    {u : (x : X) → Word (tableBits (r x) (bits (l x) (r x)))}
    {w : (x : X) → Word (volume (r x) (l x) (M x))}
    (hu : Program n v (fun x => number (u x)))
    (hw : Program n v (fun x => number (w x))) :
    Program n v (fun x => number
      (tableRead (M x) (pick (l x) (r x)) (u x) (unpackTable (r x) (l x) (M x) (w x)))) := by
  let d := fun x => bits (l x) (r x)
  let v0 := fun x => window (r x*12+d x) 0 (u x)
  let z := fun x => window (r x*12) 0 (v0 x)
  let c := fun x => window (d x) (r x*12) (v0 x)
  let s := fun x => window (hashBits (r x)) (r x*12+d x) (u x)
  have hh := hr.mul (.const 12)
  have h0 : Program n v (fun x => number (v0 x)) :=
    hu.extract (hh.add hd) (.const 0)
  have hz : Program n v (fun x => number (z x)) := h0.extract hh (.const 0)
  have hc : Program n v (fun x => number (c x)) := h0.extract hd hh
  have hs : Program n v (fun x => number (s x)) :=
    hu.extract (hashBits_small hr) (hh.add hd)
  exact Program.pack (x := fun x t => hashColumn (r x) (s x)
    ((tableDraw (M x) (pick (l x) (r x))).column t
      (unpackTable (r x) (l x) (M x) (w x),highParts (r x) (z x),c x)))
    hm (hr.mul (.const 128))
    (tableBody_program spec (hr.ix M) (hl.ix M) (ha.ix M) (hm.ix M)
      (j := fun x => x.2) hm.index (z := fun x => z x.1)
      (c := fun x => c x.1) (s := fun x => s x.1) (w := fun x => w x.1)
      (hz.ix M) (hc.ix M) (hs.ix M) (hw.ix M))

end PolylogExtractors.Stagger

end

/-! ## The complete long read for a supplied row sampler -/

section

namespace PolylogExtractors.Stagger

/-- Walk seed length at the prescribed row count and fine offset width. -/
@[expose] def walkBits (v j : ℕ) := travel (offsetBits v j) (rowCount v)

/-- Seed length for the staggered read after folding, including the shared column hash. -/
@[expose] def nextBits (v j : ℕ) := tableBits (rowCount v) (walkBits v j)

/-- Combined seed length of the folded projection and staggered table read. -/
@[expose] def longBits (v j : ℕ) := fieldBits v + nextBits v j

/-- Project at the seeded field point and retain enough bits for the table. -/
@[expose] def folded (n v j : ℕ) : Word (fieldBits v) → Word n → Word (cells v j) :=
  condense (fieldIndex v) (foldCount v j) (foldStride v) (cells v j)

variable (pick : Picker travel)

/-- Unpack the table, read shifted columns and concatenate their hashes. -/
@[expose] def stagger (v j : ℕ) (r : Word (nextBits v j)) (x : Word (cells v j)) :=
  tableRead (columns v j) (pick (offsetBits v j) (rowCount v)) r
    (unpackTable (rowCount v) (offsetBits v j) (columns v j) x)

/-- Fold, sample and hash the table, then retain the first `j` output bits. -/
@[expose] def longRead : Kernel := fun n v j r x =>
  window j 0 (composed (folded n v j) (stagger pick v j) (window (longBits v j) 0 r) x)

theorem folded_add (n v j : ℕ) (s : Word (fieldBits v)) (x y : Word n) :
    folded n v j s (x+y) = folded n v j s x + folded n v j s y := by
  have e := Folded.project_add (fieldIndex v) (foldCount v j) (foldStride v) s x y
  exact (congrArg (window (cells v j) 0) e).trans (Window.add _ _ _ _)

theorem stagger_add (v j : ℕ) (s : Word (nextBits v j)) (x y : Word (cells v j)) :
    stagger pick v j s (x+y) = stagger pick v j s x + stagger pick v j s y :=
  tableRead_add (columns v j) (pick (offsetBits v j) (rowCount v)) s
    (unpackTable (rowCount v) (offsetBits v j) (columns v j) x)
    (unpackTable (rowCount v) (offsetBits v j) (columns v j) y)

theorem long_linear : Linear (longRead pick) := by
  intro n v j s x y
  simp only [longRead, composed, folded_add, stagger_add, Window.add]

end PolylogExtractors.Stagger

end
