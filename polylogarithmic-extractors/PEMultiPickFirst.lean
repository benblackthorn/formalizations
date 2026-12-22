module

public import Mathlib.Data.Finset.Sort
public import PEMultiPickOne
import Mathlib.Order.Interval.Finset.Fin

public section
noncomputable section

/-! # Approximating all short monomials on a common event -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

/-- Logarithmic rank budget for products of at most `N` empty-row indicators. -/
@[expose] def shortCost (C a e f l h N : ℕ) :=
  singleCost a e f l h N (groupCost C a e f l h)

theorem Regime.short_products [Fintype K] {C : ℕ} (r : Regime P M n s)
    (cost : PoolCost C) (g : Margins n (deg j) s (Fintype.card I) h)
    (hp : Source p 0) (hq : Source q 0)
    (F : X → I → Word n) (L : Y → I → Word n)
    (sep : ∀ i k, word i = word k → row i = row k → i = k)
    (size : Fintype.card R ≤ 2^(2*deg j)) (N : ℕ) :
    ∃ valid : X → Y → Prop,
      chance p q (fun x y => Function.Injective (F x + L y) ∧ ¬ valid x y) ≤ 3/(2:ℝ)^(2*h) ∧
      ∀ S : Finset R, S.card ≤ N → pricedOn valid (shortCost C (deg j) e f l h N)
        (fun x y => ∏ i ∈ S, clearOn P M s row i (F x (word i)) (L y (word i))) := by
  obtain ⟨A,ha,pool⟩ := cost.rows P M s word row F L size
    (le_trans (by decide) r.hk.width) g.positive hp hq
  obtain ⟨B,hb,fund⟩ := r.universal g hp hq F L sep size N (groupCost C (deg j) e f l h)
  let Z := longList P M s h word row F L p q
  have hz := r.longList_bound g hp hq F L word row size
  let valid (x : X) (y : Y) :=
    Function.Injective (F x + L y) ∧ ¬ A x y ∧ ¬ B x y ∧ ¬ Z x y
  refine ⟨valid,?_,?_⟩
  · refine le_trans (chance_three hp hq ha hb hz ?_) ?_
    · exact fun _ _ h v w => Classical.byContradiction fun z => h.2 ⟨h.1,v,w,z⟩
    rw [← add_div,← add_div]
    norm_num
  exact fun _ hs => one_monomial hs (fun _ _ e => e.1) (fun _ _ e => e.2.2.2)
    (fun _ _ e => e.2.2.1) fund (pool valid (fun _ _ e => e.2.1))

end PolylogExtractors.Mosaic.Joint

end

/-! ## Recovering the first indices by counting earlier members -/

section

namespace PolylogExtractors.Mosaic
open Finset

variable {u p : ℕ}

/-- Count the members strictly before the indicated position. -/
@[expose] def preceding (E : Finset (Fin u)) (i : Fin u) :=
  (E.filter (fun j => j < i)).card

theorem preceding_ordered (E : Finset (Fin u)) (i : Fin E.card) :
    preceding E (E.orderEmbOfFin rfl i) = i.val := by
  let f := E.orderEmbOfFin rfl
  have eq : E.filter (fun j => j < f i) = (Iio i).image f := by
    ext j
    rw [mem_filter, mem_image]
    constructor
    · rintro ⟨hj, h⟩
      have a : j ∈ Set.range f := by
        rw [show Set.range f = ↑E from E.range_orderEmbOfFin rfl]; exact hj
      obtain ⟨k,rfl⟩ := a
      exact ⟨k, mem_Iio.mpr (f.lt_iff_lt.mp h), rfl⟩
    · rintro ⟨k,hk,rfl⟩
      exact ⟨E.orderEmbOfFin_mem rfl k, f.strictMono (mem_Iio.mp hk)⟩
  rw [preceding, eq, card_image_of_injective _ f.injective, Fin.card_Iio]

/-- A numerical test for the element in position k, starting with k = 0. -/
@[expose] def orderedValue (E : Finset (Fin u)) (k : ℕ) :=
  ∑ j : Fin u, if preceding E j = k then (if j ∈ E then 1 else 0) * j.val else 0

theorem orderedValue_eq (E : Finset (Fin u)) (h : p ≤ E.card) (k : Fin p) :
    orderedValue E k.val = (E.orderEmbOfCardLe h k).val := by
  let i := k.castLE h
  let f := E.orderEmbOfFin rfl
  rw [orderedValue, sum_eq_single (f i)]
  · have a : preceding E (f i) = k.val := preceding_ordered E i
    rw [ite_eq_left a, ite_eq_left (E.orderEmbOfFin_mem rfl i), one_mul]
    rfl
  · intro j _ hj
    by_cases he : j ∈ E
    · have a : j ∈ Set.range f := by
        rw [show Set.range f = ↑E from E.range_orderEmbOfFin rfl]; exact he
      obtain ⟨m,rfl⟩ := a
      have ne : m.val ≠ k.val := fun e => hj (congrArg f (Fin.ext e))
      exact ite_eq_right (by rw [show preceding E (f m) = m.val
        from preceding_ordered E m]; exact ne)
    simp [he]
  · simp

theorem orderedValue_of_short (E : Finset (Fin u)) (h : E.card ≤ p) :
    orderedValue E p = 0 := by
  apply sum_eq_zero
  intro j _
  by_cases he : j ∈ E
  · have a : j ∈ Set.range (E.orderEmbOfFin rfl) := by rw [E.range_orderEmbOfFin]; exact he
    obtain ⟨m, rfl⟩ := a
    rw [preceding_ordered, ite_eq_right (m.isLt.trans_le h).ne]
  simp [he]

end PolylogExtractors.Mosaic

end

/-! ## Uniform programs for row scans -/

section

namespace PolylogExtractors.Mosaic
open Finset

variable {X : Type} {N u t : X → ℕ} {v : X → ℕ → ℕ}
  {E : (x : X) → Finset (Fin (u x))}

/-- Make membership available inside subsequent loops. -/
@[expose] def rowBits {u : ℕ} (E : Finset (Fin u)) : Word u :=
  fun i => if i ∈ E then 1 else 0

theorem rowBits_val {u : ℕ} (E : Finset (Fin u)) (i : Fin u) :
    (rowBits E i).val = if i ∈ E then 1 else 0 := by
  rw [rowBits]
  split <;> rfl

theorem rowBits_program (hu : Small N v u)
    (test : Program (fun z : Steps u => N z.1) (Program.indexed v u)
      (fun z => if z.2 ∈ E z.1 then 1 else 0)) :
    Program N v (fun x => number (rowBits (E x))) :=
  .bits hu (test.agree fun _ => (rowBits_val _ _).symm)

theorem row_card_program (hu : Small N v u)
    (test : Program (fun z : Steps u => N z.1) (Program.indexed v u)
      (fun z => if z.2 ∈ E z.1 then 1 else 0)) :
    Program N v (fun x => (E x).card) := by
  refine (Program.finSum hu (q := fun x i => if i ∈ E x then 1 else 0) test).agree fun x => ?_
  simp

theorem preceding_program (hu : Small N v u) {i : (x : X) → Fin (u x)}
    (bits : Program N v (fun x => number (rowBits (E x))))
    (pi : Program N v (fun x => (i x).val)) :
    Program N v (fun x => preceding (E x) (i x)) := by
  have test := (bits.ix u).bit (i := fun z => z.2) hu.index
  have step := hu.index.p.chooseLT (pi.ix u) test (.const 0)
  refine (Program.finSum hu (q := fun x j =>
    if j.val < (i x).val then (rowBits (E x) j).val else 0) step).agree fun x => ?_
  rw [← sum_filter]
  simp only [rowBits_val, ← sum_filter, sum_const, smul_eq_mul, mul_one, preceding]
  congr 1
  ext j
  simp [and_comm]

theorem ordered_program (hu : Small N v u)
    (bits : Program N v (fun x => number (rowBits (E x)))) (pt : Program N v t) :
    Program N v (fun x => orderedValue (E x) (t x)) := by
  have pre := preceding_program (hu.ix u) (E := fun z : Steps u => E z.1)
    (i := fun z : Steps u => z.2) (bits.ix u) hu.index.p
  have test := (bits.ix u).bit (i := fun z => z.2) hu.index
  unfold orderedValue
  refine Program.finSum hu (q := fun x i =>
    if preceding (E x) i = t x then (if i ∈ E x then 1 else 0) * i.val else 0) ?_
  exact (pre.chooseEQ (pt.ix u) (test.mul hu.index.p) (.const 0)).agree fun z => by
    rw [rowBits_val]

end PolylogExtractors.Mosaic

end

/-! ## Packing the first empty rows and recovering a common subset -/

section

namespace PolylogExtractors.Mosaic
open Finset

variable {a p : ℕ}

/-- Row indices in increasing order. A short list produces the zero word. -/
@[expose] def packRows (p : ℕ) (E : Finset (Cuts.State a)) : Word (p*a) :=
  if h : p ≤ E.card then Strip.pack (fun i => indexWord (E.orderEmbOfCardLe h i)) else 0

theorem packRows_common {E F : Finset (Cuts.State a)}
    (he : p ≤ E.card) (hf : p ≤ F.card) (eq : packRows p E = packRows p F) :
    E.orderEmbOfCardLe he = F.orderEmbOfCardLe hf := by
  rw [packRows, packRows, dite_eq_left he, dite_eq_left hf] at eq
  exact RelEmbedding.ext fun i => indexWord_inj a (congrFun (Strip.inj eq) i)

/-- An output shared by any number of sufficiently large sets certifies
    the same p-element subset in all of them. -/
theorem packRows_subset (hp : p ≤ 2^a) (w : Word (p*a)) :
    ∃ S : Finset (Cuts.State a), S.card = p ∧
      ∀ E : Finset (Cuts.State a), p ≤ E.card → packRows p E = w → S ⊆ E := by
  by_cases h : ∃ F : Finset (Cuts.State a), p ≤ F.card ∧ packRows p F = w
  · obtain ⟨F, hf, rfl⟩ := h
    refine ⟨univ.image (F.orderEmbOfCardLe hf), ?_, ?_⟩
    · rw [card_image_of_injective _ (F.orderEmbOfCardLe hf).injective, card_univ,
        Fintype.card_fin]
    intro E he eq
    rw [← packRows_common he hf eq]
    exact image_subset_iff.mpr fun i _ => E.orderEmbOfCardLe_mem he i
  obtain ⟨S, _, hs⟩ := exists_subset_card_eq
    (s := (univ : Finset (Cuts.State a))) (n := p) (by simpa [Cuts.State] using hp)
  exact ⟨S, hs, fun E he eq => (h ⟨E,he,eq⟩).elim⟩

/-- Positions past the end of the list use row zero. -/
@[expose] def orderedIndex (E : Finset (Cuts.State a)) (j : ℕ) : Cuts.State a :=
  ⟨orderedValue E j, by
    by_cases h : j < E.card
    · exact (orderedValue_eq E le_rfl (⟨j,h⟩ : Fin E.card)).trans_lt (Fin.isLt _)
    rw [orderedValue_of_short E (le_of_not_gt h)]
    exact Nat.pow_pos (by decide)⟩

theorem packRows_program {X : Type} {N a p : X → ℕ} {v : X → ℕ → ℕ}
    {E : (x : X) → Finset (Cuts.State (a x))}
    (ha : Small N v (fun x => 2^a x)) (hp : Small N v p)
    (test : Program (fun z : Steps (fun x => 2^a x) => N z.1)
      (Program.indexed v (fun x => 2^a x)) (fun z => if z.2 ∈ E z.1 then 1 else 0)) :
    Program N v (fun x => number (packRows (p x) (E x))) := by
  have small : Small N v a := (ha.log (by decide : 1 < 2)).agree fun x =>
    Nat.log_pow (by decide : 1 < 2) _
  have bits := rowBits_program (E := E) ha test
  have term := ordered_program (ha.ix p) (E := fun z : Steps p => E z.1)
    (bits.ix p) hp.index.p
  have pack := Program.pack hp small
    (x := fun x j => indexWord (orderedIndex (E x) j.val))
    (term.agree fun z => (indexWord_number (orderedIndex (E z.1) z.2.val)).symm)
  refine (hp.p.chooseLE (row_card_program (E := E) ha test) pack (.const 0)).agree fun x => ?_
  by_cases h : p x ≤ (E x).card
  · rw [ite_eq_left h, packRows, dite_eq_left h]
    apply congrArg number
    apply congrArg Strip.pack
    funext i
    exact congrArg indexWord (Fin.ext (orderedValue_eq (E x) h i))
  simp [packRows, h, number]

end PolylogExtractors.Mosaic

end

/-! ## The disjoint cases of a prescribed packed answer -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {R : Type} [LinearOrder R] {p : ℕ} {E S : Finset R}

/-- The least `p` elements of `E`, or all of `E` if fewer exist. -/
@[expose] def firstRows (p : ℕ) (E : Finset R) : Finset R :=
  if h : p ≤ E.card then univ.image (E.orderEmbOfCardLe h) else E

theorem first_card (p : ℕ) (E : Finset R) :
    (firstRows p E).card = min p E.card := by
  unfold firstRows
  split
  · next h =>
    rw [card_image_of_injective _ (E.orderEmbOfCardLe h).injective,
      card_univ,Fintype.card_fin,min_eq_left h]
  exact (min_eq_right (by omega)).symm

theorem first_sub (p : ℕ) (E : Finset R) : firstRows p E ⊆ E := by
  unfold firstRows
  split
  · next h => exact image_subset_iff.mpr fun i _ => E.orderEmbOfCardLe_mem h i
  exact Subset.rfl

theorem first_initial {i j : R} (hi : i ∈ firstRows p E) (hj : j ∈ E) (hle : j ≤ i) :
    j ∈ firstRows p E := by
  by_cases h : p ≤ E.card
  · rw [firstRows,dite_eq_left h] at hi ⊢
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    obtain ⟨l,hl⟩ := (show j ∈ Set.range (E.orderEmbOfFin rfl) by
      rw [range_orderEmbOfFin]; exact hj)
    have h₁ : l ≤ Fin.castLE h k := (E.orderEmbOfFin rfl).le_iff_le.mp
      (show E.orderEmbOfFin rfl l ≤ E.orderEmbOfCardLe h k from hl.trans_le hle)
    have h₂ : l.val < p := lt_of_le_of_lt (show l.val ≤ k.val from h₁) k.isLt
    exact mem_image.mpr ⟨⟨l.val,h₂⟩,mem_univ _,hl⟩
  simpa only [firstRows,dite_eq_right h] using hj

/-- The positions forbidden to be empty in the case specified by S. -/
@[expose] def banned (p : ℕ) (S : Finset R) (j : R) :=
  j ∉ S ∧ (S.card < p ∨ ∃ i ∈ S, j ≤ i)

theorem first_iff (hs : S.card ≤ p) :
    firstRows p E = S ↔ S ⊆ E ∧ ∀ j ∈ E, ¬ banned p S j := by
  constructor
  · rintro rfl
    refine ⟨first_sub p E,?_⟩
    rintro j hj ⟨hn,h|⟨i,hi,hji⟩⟩
    · rw [first_card] at h
      have lt : ¬ p ≤ E.card := by omega
      exact hn (by simpa only [firstRows,dite_eq_right lt] using hj)
    exact hn (first_initial hi hj hji)
  rintro ⟨he,hb⟩
  have hcard := card_le_card he
  have sub : S ⊆ firstRows p E := by
    intro i hi
    by_contra hn
    have hnot : ¬ firstRows p E ⊆ S := by
      intro h
      have hc : (firstRows p E).card < S.card :=
        card_lt_card ⟨h,fun e => hn (e hi)⟩
      rw [first_card] at hc
      omega
    obtain ⟨j,hj,hjs⟩ := not_subset.mp hnot
    exact hb j (first_sub p E hj)
      ⟨hjs,Or.inr ⟨i,hi,le_of_not_gt (fun h => hn (first_initial hj (he hi) h.le))⟩⟩
  refine (eq_of_subset_of_card_le sub ?_).symm
  by_cases h : S.card < p
  · have h' : E ⊆ S := by
      intro j hj
      by_contra hn
      exact hb j hj ⟨hn,Or.inl h⟩
    exact card_le_card ((first_sub p E).trans h')
  rw [first_card]
  omega

theorem pack_first {a : ℕ} (p : ℕ) (E : Finset (Cuts.State a)) :
    packRows p (firstRows p E) = packRows p E := by
  by_cases h : p ≤ E.card
  · have hc : (firstRows p E).card = p := (first_card p E).trans (min_eq_left h)
    have h₁ : E.orderEmbOfCardLe h = (firstRows p E).orderEmbOfFin hc :=
      orderEmbOfFin_unique' hc (fun i => by
        rw [firstRows,dite_eq_left h]; exact mem_image_of_mem _ (mem_univ _))
    have h₂ : (firstRows p E).orderEmbOfCardLe hc.ge = (firstRows p E).orderEmbOfFin hc :=
      orderEmbOfFin_unique' hc ((firstRows p E).orderEmbOfCardLe_mem hc.ge)
    rw [packRows,packRows,dite_eq_left hc.ge,dite_eq_left h,h₁,h₂]
  simp only [firstRows,dite_eq_right h]

end PolylogExtractors.Mosaic.Joint

end
