module

public import PEMultiPickExtend

public section
noncomputable section

/-! # The rectangular array and its private tags -/

section

namespace PolylogExtractors.Mosaic

/-- Indices of the auxiliary sites in one row's panel. -/
abbrev BundleIndex (a : ℕ) := Fin (bundleCount a)
/-- A row paired with either a column index or a panel position. -/
abbrev GridIndex (a : ℕ) := Slot (Cuts.State a) (Cuts.State a) (BundleIndex a)

variable {a e : ℕ}

/-- Flatten the grid, listing cell slots before panel slots within each row. -/
@[expose] def linearIndex (v : GridIndex a) : Fin (2^a * (2^a + bundleCount a)) :=
  finProdFinEquiv (v.1, finSumFinEquiv v.2)

theorem linearIndex_inj : Function.Injective (linearIndex (a := a)) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  have eq := finProdFinEquiv.injective h
  have hij : i = j := congrArg Prod.fst eq
  have hst : s = t := finSumFinEquiv.injective (congrArg Prod.snd eq)
  rw [hij,hst]

/-- Injective `e/2`-bit tags obtained by numbering all grid slots. -/
@[expose] def privateTags (ha : 80 ≤ a) (he : 6*a ≤ e) :
    GridIndex a ↪ Word (e/2) where
  toFun v := Place.word (e/2) (linearIndex v).val
  inj' := by
    have h (v : GridIndex a) : (linearIndex v).val < 2^(e/2) :=
      (linearIndex v).isLt.trans_le (Nat.le_of_succ_le (tag_room ha he))
    intro x y eq
    have same := congrArg number eq
    change number (Place.word (e/2) (linearIndex x).val) =
      number (Place.word (e/2) (linearIndex y).val) at same
    rw [Place.number_word, Place.number_word, Nat.mod_eq_of_lt (h x),
      Nat.mod_eq_of_lt (h y)] at same
    exact linearIndex_inj (Fin.ext same)

theorem privateTags_number (ha : 80 ≤ a) (he : 6*a ≤ e) (v : GridIndex a) :
    number (privateTags ha he v) = (linearIndex v).val := by
  rw [show privateTags ha he v = Place.word (e/2) (linearIndex v).val from rfl,
    Place.number_word, Nat.mod_eq_of_lt]
  exact (linearIndex v).isLt.trans_le (Nat.le_of_succ_le (tag_room ha he))

theorem gridCard (a : ℕ) :
    Fintype.card (GridIndex a) = 2^a * (2^a + bundleCount a) := by
  simp [GridIndex, Slot, Cuts.State, BundleIndex, Fintype.card_sigma]

end PolylogExtractors.Mosaic

end

/-! ## Decoding the two folded labels without losing any bits -/

section

namespace PolylogExtractors.Mosaic

variable {n d r f l : ℕ}

/-- Reindex a word and split it into r consecutive blocks of d bits. -/
@[expose] def blocks (h : n = r*d) (x : Word n) : Fin r → Word d :=
  Strip.unpack (Strip.relabel h x)

theorem blocks_inj (h : n = r*d) : Function.Injective (blocks h) := by
  intro x y eq
  apply Strip.relabel_inj h
  funext i
  obtain ⟨⟨u,v⟩,rfl⟩ := finProdFinEquiv.surjective i
  exact congrFun (congrFun eq u) v

/-- Each pair occupies two successive blocks of length f. -/
@[expose] def decodeData (f l : ℕ) (x : Word (2*f*l)) : TagData f l :=
  fun i =>
    let v := blocks (Nat.mul_comm (2*f) l) x i
    (Strip.unpack v 0, Strip.unpack v 1)

theorem decodeData_inj (f l : ℕ) : Function.Injective (decodeData f l) := by
  intro x y h
  apply blocks_inj (Nat.mul_comm (2*f) l)
  funext i
  apply blocks_inj (r := 2) (d := f) rfl
  funext j
  have hx := congrFun h i
  have hcases : j = 0 ∨ j = 1 := by omega
  rcases hcases with rfl | rfl
  · exact congrArg Prod.fst hx
  exact congrArg Prod.snd hx

/-- The `d`-bit encoding of a state numbered below `2^d`. -/
@[expose] def indexWord (i : Cuts.State d) : Word d := Place.word d i.val

theorem indexWord_number (i : Cuts.State d) : number (indexWord i) = i.val := by
  rw [indexWord, Place.number_word, Nat.mod_eq_of_lt i.isLt]

theorem indexWord_inj (d : ℕ) : Function.Injective (indexWord (d := d)) := by
  intro x y h
  apply Fin.ext
  rw [← indexWord_number x, ← indexWord_number y, h]

end PolylogExtractors.Mosaic

end

/-! ## Linear site labels for the grid -/

section

namespace PolylogExtractors.Mosaic
open Tower

/-- Both widths are multiples of the degree of the indexing field. -/
structure FoldLayout (j e f l : ℕ) where
  /-- Step between successive Frobenius iterates used in a folded projection. -/
  stride : ℕ
  /-- Number of indexing field elements forming one address. -/
  addr : ℕ
  /-- Number of indexing field elements encoding all data pairs at one site. -/
  data : ℕ
  addr_eq : addr * deg j = e
  data_eq : data * deg j = 2*f*l

variable {j e f l n : ℕ}

namespace FoldLayout

variable (P : FoldLayout j e f l)

/-- Folded address and data at column `i`, reused across rows. -/
@[expose] def cell (i : Cuts.State (deg j)) (x : Word n) : Site e f l :=
  (Strip.relabel P.addr_eq (Folded.project j P.addr P.stride (indexWord i) x),
   decodeData f l (Strip.relabel P.data_eq (Folded.project j P.data P.stride (indexWord i) x)))

theorem widthA (r : ℕ) : r * P.addr * deg j = r * e := by rw [mul_assoc, P.addr_eq]

theorem widthD (r : ℕ) : r * P.data * deg j = r * (2*f*l) := by rw [mul_assoc, P.data_eq]

/-- Site `b` of the `r`-site panel projected at row `i`. -/
@[expose] def panel (r : ℕ) (i : Cuts.State (deg j)) (x : Word n) (b : Fin r) : Site e f l :=
  (blocks (P.widthA r) (Folded.project j (r * P.addr) P.stride (indexWord i) x) b,
   decodeData f l (blocks (P.widthD r)
      (Folded.project j (r * P.data) P.stride (indexWord i) x) b))

/-- Column labels repeat across the rows. The extra tags use the row label. -/
@[expose] def labels (x : Word n) (v : GridIndex (deg j)) : Site e f l :=
  match v.2 with
  | .inl i => P.cell i x
  | .inr b => P.panel _ v.1 x b

theorem labels_add (x y : Word n) : P.labels (x+y) = P.labels x + P.labels y := by
  funext v
  rcases v with ⟨i,k|b⟩
  · change P.cell k (x+y) = P.cell k x + P.cell k y
    unfold cell
    rw [Folded.project_add, Folded.project_add]
    rfl
  change P.panel _ i (x+y) b = P.panel _ i x b + P.panel _ i y b
  unfold panel
  rw [Folded.project_add, Folded.project_add]
  rfl

end FoldLayout
end PolylogExtractors.Mosaic

end

/-! ## Two different words give the same cell address at few columns -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower Polynomial

variable {j e f l n : ℕ}

private theorem first_degree (x : Word n) (j i : ℕ) :
    (Vertex.row j i 0 x).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro p _
  refine (natDegree_smul_le _ _).trans ?_
  apply (natDegree_monomial_le _).trans
  simpa only [pow_zero,mul_one] using (Nat.mod_le p.val (q i)).trans p.isLt.le

private theorem first_read {i r u : ℕ} {x y : Word n} {z : K j} (hr : 0 < r)
    (h : Vertex.folded j i r u z x = Vertex.folded j i r u z y) :
    eval z (Vertex.row j i 0 x) = eval z (Vertex.row j i 0 y) := by
  have h' := congrArg (fun w => Vertex.decode j r w ⟨0,hr⟩) h
  simpa only [Vertex.decode,Vertex.folded,Strip.read,LinearEquiv.symm_apply_apply,
    mul_zero] using h'

theorem addresses (P : FoldLayout j e f l) (ha : 0 < P.addr)
    {x y : Word n} (ne : x ≠ y) :
    (univ.filter fun i : Cuts.State (deg j) => (P.cell i x).1 = (P.cell i y).1).card ≤ n := by
  let v (i : Cuts.State (deg j)) := (bits j).symm (indexWord i)
  have inj : Function.Injective v := (bits j).symm.injective.comp (indexWord_inj _)
  let i := level n
  let Q := Vertex.row j i 0 x - Vertex.row j i 0 y
  have nz : Q ≠ 0 := by
    intro hz
    have eq := sub_eq_zero.mp hz
    have same := congrArg (eval₂ (Vertex.embed j i) (alpha (j+i))) eq
    rw [Vertex.power,Vertex.power,pow_zero,pow_one,pow_one] at same
    exact ne (Vertex.distinct j (show n ≤ q i from Nat.le_pow_clog (by decide) _) same)
  have hd : Q.natDegree ≤ n :=
    natDegree_sub_le _ _ |>.trans (max_le (first_degree x j i) (first_degree y j i))
  rw [← card_image_of_injective _ inj]
  apply le_trans _ hd
  apply card_le_degree_of_subset_roots
  intro z hz
  obtain ⟨t,ht,rfl⟩ := mem_image.mp (mem_val.mp hz)
  have h := (mem_filter.mp ht).2
  rw [mem_roots nz,IsRoot.def]
  unfold Q
  rw [eval_sub,sub_eq_zero]
  exact first_read ha (Strip.relabel_inj P.addr_eq h)

end PolylogExtractors.Mosaic.Joint

end

/-! ## Counting cells which share a tag and a summed address -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {κ R I K : Type} [Fintype κ] [Fintype R] {j e f l n : ℕ}

/-- Another position shares both the tag and address of `i`. -/
@[expose] def conflicts (tag : κ → K) (z : κ → Word e) (i : κ) :=
  ∃ i' : κ, i ≠ i' ∧ tag i = tag i' ∧ z i = z i'

/-- For distinct cells with the same tag, the column is fixed and the words differ.
    Each such pair of words has at most `n` agreeing columns. -/
theorem conflicts_bound (P : FoldLayout j e f l) (ha : 0 < P.addr)
    (enc : R × Cuts.State (deg j) ≃ κ) (tag : κ → K)
    (word : R → I) (row : R → Cuts.State (deg j))
    (sep : ∀ r s, word r = word s → row r = row s → r = s)
    (same : ∀ r s i i', tag (enc (r,i)) = tag (enc (s,i')) → row r = row s ∧ i = i')
    (z : κ → Word e) (u : I → Word n) (hu : Function.Injective u)
    (labels : ∀ r i, z (enc (r,i)) = (P.cell i (u (word r))).1) :
    (univ.filter (conflicts tag z)).card ≤ (Fintype.card R)^2*n := by
  let S (r s : R) := if word r = word s then ∅ else
    univ.filter fun i : Cuts.State (deg j) => (P.cell i (u (word r))).1 = (P.cell i (u (word s))).1
  let V (w : R × R) := (S w.1 w.2).image fun i => enc (w.1,i)
  have size (w : R × R) : (V w).card ≤ n := by
    refine card_image_le.trans ?_
    unfold S
    split
    · simp
    next h => exact addresses P ha (fun eq => h (hu eq))
  have sub : univ.filter (conflicts tag z) ⊆ univ.biUnion V := by
    intro i hi
    obtain ⟨i',ne,eq,meet⟩ := (mem_filter.mp hi).2
    obtain ⟨⟨r,t⟩,rfl⟩ := enc.surjective i
    obtain ⟨⟨s,v⟩,rfl⟩ := enc.surjective i'
    obtain ⟨he,rfl⟩ := same r s t v eq
    have hn : word r ≠ word s := fun h => ne (by rw [sep r s h he])
    rw [labels,labels] at meet
    refine mem_biUnion.mpr ⟨(r,s),mem_univ _,mem_image.mpr ⟨t,?_,rfl⟩⟩
    exact (show t ∈ S r s from by simpa only [S,hn,↓reduceIte,mem_filter,
      mem_univ,true_and] using meet)
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (fun w _ => size w)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_prod,smul_eq_mul,sq]

end PolylogExtractors.Mosaic.Joint

end

/-! ## The retained positions, in row order -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

/-- Row and column indices ordered lexicographically for sequential cell tests. -/
abbrev Cell (R J : Type) := Lex (R × J)
/-- All auxiliary site labels shared across one row. -/
abbrev Panel (j e f l : ℕ) := BundleIndex (deg j) → Site e f l

variable {R I X Y : Type} {j e f l n : ℕ}

/-- Cell label at the given column of the word assigned to this row. -/
@[expose] def cellView (P : FoldLayout j e f l) (word : R → I)
    (F : X → I → Word n) (x : X) (i : Cell R (Cuts.State (deg j))) :=
  P.cell (ofLex i).2 (F x (word (ofLex i).1))

/-- Panel projected from each assigned word at its specified grid row. -/
@[expose] def panelView (P : FoldLayout j e f l) (word : R → I)
    (row : R → Cuts.State (deg j)) (F : X → I → Word n) (x : X) (r : R) : Panel j e f l :=
  P.panel _ (row r) (F x (word r))

/-- Grid tag at the assigned row and the cell's column. -/
@[expose] def cellTag (tag : GridIndex (deg j) ↪ Word (e/2)) (row : R → Cuts.State (deg j))
    (i : Cell R (Cuts.State (deg j))) :=
  tag ⟨row (ofLex i).1,.inl (ofLex i).2⟩

theorem cellTag_eq {tag : GridIndex (deg j) ↪ Word (e/2)}
    {row : R → Cuts.State (deg j)} {u v : Cell R (Cuts.State (deg j))}
    (h : cellTag tag row u = cellTag tag row v) :
    row (ofLex u).1 = row (ofLex v).1 ∧ (ofLex u).2 = (ofLex v).2 := by
  have he := tag.injective h
  exact ⟨congrArg Sigma.fst he,Sum.inl.inj (congrArg (fun w : GridIndex (deg j) => w.2) he)⟩

variable [Fintype R]

theorem collision_count (P : FoldLayout j e f l) (ha : 0 < P.addr)
    (tag : GridIndex (deg j) ↪ Word (e/2)) (word : R → I) (row : R → Cuts.State (deg j))
    (sep : ∀ r s, word r = word s → row r = row s → r = s)
    (F : X → I → Word n) (L : Y → I → Word n) (size : Fintype.card R ≤ n^9)
    (x : X) (y : Y) (h : Function.Injective (F x + L y)) :
    (univ.filter (conflicts (cellTag tag row) (fun i =>
      (cellView P word F x i).1 + (cellView P word L y i).1))).card ≤ n^19 := by
  refine le_trans (conflicts_bound P ha toLex _ word row sep
    (fun _ _ _ _ h => cellTag_eq h) _ _ h ?_) ?_
  · intro r i
    change (P.cell i (F x (word r))).1 + (P.cell i (L y (word r))).1 =
      (P.cell i (F x (word r) + L y (word r))).1
    unfold FoldLayout.cell
    rw [Folded.project_add]
    rfl
  exact (Nat.mul_le_mul_right n (Nat.pow_le_pow_left size 2)).trans_eq
    (by rw [← pow_mul,← pow_succ])

theorem cell_size (hk : IndexRange n (deg j)) (size : Fintype.card R ≤ n^9) :
    Fintype.card (Cell R (Cuts.State (deg j))) ≤ n^10 * 2^deg j ∧
    Fintype.card (Cell R (Cuts.State (deg j))) + 1 ≤ 2^deg j *
      (2^deg j + bundleCount (deg j)) + 1 := by
  simp only [Cell,Fintype.card_lex,Fintype.card_prod,Cuts.State,Fintype.card_fin]
  have h := hk.large
  exact ⟨Nat.mul_le_mul_right _ (size.trans (Nat.pow_le_pow_right (by omega) (by decide))),
    Nat.succ_le_succ (Nat.mul_le_mul (size.trans (hk.reserve_le
      (by decide))) (Nat.le_add_right _ _))⟩

end PolylogExtractors.Mosaic.Joint

end

/-! ## Conditioning on a fixed set of bundle values -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Boxes

variable {X Y A B : Type} [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}

/-- Inputs whose disclosed label under `u` equals `a`. -/
@[expose] def fiberAt (u : X → A) (a : A) := univ.filter fun x => u x = a

/-- On a null history use the original source. This convention also
defines the lists for transcripts that cannot occur. -/
@[expose] def freeze (p : X → ℝ) (u : X → A) (a : A) :=
  if 0 < wt p (fiberAt u a) then Boxes.cond p (fiberAt u a) else p

theorem freeze_source (hp : Source p 0) (u : X → A) (a : A) :
    Source (freeze p u a) 0 := by
  unfold freeze
  split
  · next h => exact is_source hp.1 h
  exact hp

theorem freeze_balance (hp : Source p 0) (u : X → A) (x y : X) :
    p x * freeze p u (u x) y = p y * freeze p u (u y) x := by
  have eq (v w : X) : p v * freeze p u (u v) w = p v * Boxes.cond p (fiberAt u (u v)) w := by
    unfold freeze
    split
    · rfl
    next hn =>
      have le := single_le_sum (f := p) (fun i _ => hp.1 i)
        (show v ∈ fiberAt u (u v) from mem_filter.mpr ⟨mem_univ _,rfl⟩)
      have hz : p v = 0 := le_antisymm (le.trans (le_of_not_gt hn)) (hp.1 v)
      rw [hz,zero_mul,zero_mul]
  rw [eq,eq]
  by_cases e : u x = u y
  · rw [e,Boxes.cond,Boxes.cond]
    have hx : x ∈ fiberAt u (u y) := mem_filter.mpr ⟨mem_univ _,e⟩
    have hy : y ∈ fiberAt u (u y) := mem_filter.mpr ⟨mem_univ _,rfl⟩
    rw [ite_eq_left hx,ite_eq_left hy,← mul_div_assoc,← mul_div_assoc,mul_comm (p x)]
  simp [Boxes.cond,fiberAt,e,Ne.symm e]

theorem freeze_average (hp : Source p 0) (u : X → A) (G : A → X → ℝ) :
    (∑ x, p x * G (u x) x) = ∑ x, p x * ∑ y, freeze p u (u x) y * G (u x) y := by
  have eq (x y : X) : p x * (freeze p u (u x) y * G (u x) y) =
      p y * G (u y) y * freeze p u (u y) x := by
    rw [← mul_assoc]
    by_cases e : u x = u y
    · rw [freeze_balance hp,e,mul_right_comm]
    have hz : p x * freeze p u (u x) y = 0 := by
      unfold freeze
      split
      · simp [Boxes.cond,fiberAt,Ne.symm e]
      next hn =>
        have le := single_le_sum (f := p) (fun i _ => hp.1 i)
          (show x ∈ fiberAt u (u x) from mem_filter.mpr ⟨mem_univ _,rfl⟩)
        exact mul_eq_zero_of_left (le_antisymm (le.trans (le_of_not_gt hn)) (hp.1 x)) _
    rw [mul_right_comm (p y),← freeze_balance hp u x y,hz,zero_mul,zero_mul]
  simp only [mul_sum,eq]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum,(freeze_source hp u (u x)).2.1,mul_one]

end PolylogExtractors.Mosaic.Joint

end
