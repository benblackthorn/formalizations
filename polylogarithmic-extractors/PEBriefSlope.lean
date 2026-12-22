module

public import PEMultiPickStep

public section
noncomputable section

/-! # A local filter for the positions handled by each side -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {R X Y : Type} [Fintype X] [Fintype Y] {L : ℕ}
  {M : R → X → Y → ℂ} {valid : X → Y → Prop} {bad : R → X → Y → Prop}

/-- A matrix of complex rank at most 2^L agrees with `M` on valid pairs. -/
@[expose] def pricedOn (valid : X → Y → Prop) (L : ℕ) (M : X → Y → ℂ) :=
  ∃ G : X → Y → ℂ, Price L G ∧ ∀ x y, valid x y → G x y = M x y

theorem pricedOn.mul {K : ℕ} {F G : X → Y → ℂ} (hf : pricedOn valid L F)
    (hg : pricedOn valid K G) : pricedOn valid (L+K) (fun x y => F x y * G x y) := by
  obtain ⟨f,pf,ef⟩ := hf
  obtain ⟨g,pg,eg⟩ := hg
  exact ⟨_,pf.mul pg,fun x y h => congrArg₂ (· * ·) (ef x y h) (eg x y h)⟩

theorem filter_price [DecidableEq R] (S : Finset R)
    (free : ∀ U : Finset R, Price 0 (fun x y =>
      if U = S.filter (fun i => bad i x y) then 1 else 0))
    (patches : ∀ U ⊆ S, patchable M valid bad L U) :
    pricedOn valid (S.card+L)
      (fun x y => ∏ i ∈ S, if bad i x y then M i x y else 1) := by
  unfold patchable at patches
  choose! G price exactOn using patches
  let D (U : Finset R) (x : X) (y : Y) : ℂ :=
    if U = S.filter (fun i => bad i x y) then 1 else 0
  refine ⟨_,Price.sum S.powerset (fun U x y => D U x y * G U x y)
    (card_powerset S).le ?_,?_⟩
  · intro U hu
    simpa only [zero_add,D] using (free U).mul (price U (mem_powerset.mp hu))
  intro x y ok
  let U := S.filter fun i => bad i x y
  have sub : U ⊆ S := filter_subset _ _
  rw [sum_eq_single_of_mem U (mem_powerset.mpr sub)]
  · rw [show D U x y = 1 from ite_eq_left rfl,one_mul,
      exactOn U sub x y ok (fun _ hi => (mem_filter.mp hi).2)]
    exact prod_filter _ _
  intro V _ ne
  rw [show D V x y = 0 from ite_eq_right ne,zero_mul]

omit [Fintype X] in
theorem free_left [DecidableEq R] (S U : Finset R) (bad : R → X → Prop) :
    Price 0 (fun x (_ : Y) => if U = S.filter (fun i => bad i x) then 1 else 0) := by
  simpa only [mul_one] using Price.sep
    (fun x => if U = S.filter (fun i => bad i x) then (1:ℂ) else 0) (fun _ : Y => 1)

omit [Fintype X] in
theorem free_right [DecidableEq R] (S U : Finset R) (bad : R → Y → Prop) :
    Price 0 (fun (_ : X) y => if U = S.filter (fun i => bad i y) then 1 else 0) := by
  simpa only [one_mul] using Price.sep (fun _ : X => 1)
    (fun y => if U = S.filter (fun i => bad i y) then (1:ℂ) else 0)

end PolylogExtractors.Mosaic.Joint

end

/-! ## Price rules with a single common good event -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I X Y : Type} [Fintype X] [Fintype Y] {L K : ℕ} {valid : X → Y → Prop}
  {F G : X → Y → ℂ}

omit [Fintype X] [Fintype Y] in
theorem pricedOn.of_price (hf : Price L F) : pricedOn valid L F :=
  ⟨F,hf,fun _ _ _ => rfl⟩

omit [Fintype X] [Fintype Y] in
theorem pricedOn.mono (hf : pricedOn valid L F) (h : L ≤ K) : pricedOn valid K F := by
  obtain ⟨M,pr,eq⟩ := hf
  exact ⟨M,pr.mono h,eq⟩

omit [Fintype X] [Fintype Y] in
theorem pricedOn.agree (hf : pricedOn valid L F)
    (he : ∀ x y, valid x y → F x y = G x y) : pricedOn valid L G := by
  obtain ⟨M,pr,eq⟩ := hf
  exact ⟨M,pr,fun x y h => (eq x y h).trans (he x y h)⟩

theorem pricedOn.sum (S : Finset I) (f : I → X → Y → ℂ) (hs : S.card ≤ 2^K)
    (hf : ∀ i ∈ S, pricedOn valid L (f i)) :
    pricedOn valid (K+L) (fun x y => ∑ i ∈ S, f i x y) := by
  unfold pricedOn at hf
  choose! G cost eq using hf
  exact ⟨_,Price.sum S G hs cost,fun x y h => sum_congr rfl (fun i hi => eq i hi x y h)⟩

theorem product_cost (S : Finset I) (P : I → X → Y → ℂ) (h : ∀ i, Price L (P i)) :
    Price (S.card * L) (fun x y => ∏ i ∈ S, P i x y) :=
  Price.prod S P (fun i _ => h i)

/-- Setting `F` to one where the test fails costs at most two extra bits of rank. -/
theorem mask_cost (pass : X → Y → Prop) (hp : Price 0 (fun x y => if pass x y then 1 else 0))
    (h : Price L F) : Price (L+2) (fun x y => if pass x y then F x y else 1) := by
  have p := hp.mul (h.sub ((Price.const 1).mono (Nat.zero_le _)))
  have z := p.add ((Price.const 1).mono (Nat.zero_le _))
  rw [zero_add] at z
  convert z using 1
  funext x y
  by_cases b : pass x y <;> simp [b]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Simultaneous approximation for small groups of rows -/

section

namespace PolylogExtractors.Mosaic

open Classical Finset

variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

/-- The extra `a * m` bits of precision pay for the union of the error sets
over all groups of at most `m` rows. -/
theorem pool {a m H L : ℕ} (hi : Fintype.card I + 1 ≤ 2 ^ a)
    (M : Finset I → X → Y → ℝ)
    (f : ∀ S : Finset I, S.card ≤ m → Lift.Fits (M S) (H + a * m) L)
    {μ : X → ℝ} {ν : Y → ℝ} (hμ : Source μ 0) (hν : Source ν 0) :
    ∃ B : Finset I → Matrix X Y ℂ,
      (∀ S : Finset I, S.card ≤ m → (B S).rank ≤ 2 ^ L) ∧
      (∑ x, μ x * ∑ y, ν y *
        (if ∀ S : Finset I, S.card ≤ m → B S x y = (M S x y : ℂ) then 0 else (1 : ℝ))) ≤
        1 / (2 : ℝ) ^ H := by
  choose! B hr he using fun S hS => f S hS μ ν hμ hν
  refine ⟨B, hr, ?_⟩
  let T := univ.filter (fun S : Finset I => S.card ≤ m)
  let err (S : Finset I) (x : X) (y : Y) : ℝ := if B S x y = (M S x y : ℂ) then 0 else 1
  have hcard : (T.card : ℝ) ≤ (2 : ℝ) ^ (a * m) := by
    rw [pow_mul]
    exact_mod_cast (sparse_count (I := I) m).trans (Nat.pow_le_pow_left hi m)
  calc
    _ ≤ ∑ S ∈ T, ∑ x, μ x * ∑ y, ν y * err S x y := by
      rw [sum_comm]
      refine sum_le_sum fun x _ => ?_
      rw [← mul_sum, sum_comm]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (hμ.1 x)
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hν.1 y)
      have hn (S : Finset I) (_ : S ∈ T) : 0 ≤ err S x y := ite_nonneg le_rfl zero_le_one
      split
      · exact sum_nonneg hn
      next h =>
        obtain ⟨S, hS⟩ := not_forall.mp h
        obtain ⟨hs, hbad⟩ := not_imp.mp hS
        have ht : S ∈ T := mem_filter.mpr ⟨mem_univ _, hs⟩
        have e : err S x y = 1 := ite_eq_right hbad
        exact e.symm.le.trans (single_le_sum (f := fun R => err R x y) hn ht)
    _ ≤ ∑ _S ∈ T, 1 / (2 : ℝ) ^ (H + a * m) :=
      sum_le_sum fun S hS => he S (mem_filter.mp hS).2
    _ ≤ (2 : ℝ) ^ (a * m) * (1 / 2 ^ (H + a * m)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 1 / (2 : ℝ) ^ H := by
      rw [pow_add, div_mul_eq_div_div, mul_div_cancel₀ _ (by positivity)]

end PolylogExtractors.Mosaic

end

/-! ## Rank bounds for row signatures and truncated inclusion-exclusion -/

section

namespace PolylogExtractors.Mosaic

open Classical Finset

/-- Each signature selects one row of the table of `g`. -/
theorem left_sig {X Y A : Type} [Fintype Y] [Fintype A] {L : ℕ}
    (z : X → A) (g : A → Y → ℂ) (h : Fintype.card A ≤ 2 ^ L) :
    Price L (fun x y => g (z x) y) :=
  ((Matrix.of g).rank_submatrix_le z id).trans ((Matrix.of g).rank_le_card_height.trans h)

/-- The expansion has at most `2 ^ (t * a)` terms, each of price at most `K + t * L`. -/
theorem cut_price {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {a t L K : ℕ}
    (hi : Fintype.card I + 1 ≤ 2 ^ a) (E : I → X → Y → Prop)
    (h : ∀ S : Finset I, S.card ≤ t →
      Price (K + S.card * L) (fun x y => if ∀ i ∈ S, E i x y then 1 else 0)) :
    Price (K + t * (a + L)) (fun x y => (cut t (univ.filter fun i => E i x y).card : ℂ)) := by
  let c (S : Finset I) := Complex.ofReal ((-1 : ℝ) ^ S.card)
  rw [Nat.mul_add, add_left_comm K]
  simp only [cut_expand, prod_boole, Complex.ofReal_sum, Complex.ofReal_mul,
    apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
  refine Price.sum _ (fun S x y => c S * (if ∀ i ∈ S, E i x y then 1 else 0)) ?_ ?_
  · rw [Nat.mul_comm t a, pow_mul]
    exact (sparse_count t).trans (Nat.pow_le_pow_left hi t)
  · intro S hS
    have hs := (mem_filter.mp hS).2
    have bound := (h S hs).mono (Nat.add_le_add_left (Nat.mul_le_mul_right L hs) K)
    simpa only [zero_add] using (Price.const (c S)).mul bound

end PolylogExtractors.Mosaic

end

/-! ## The two pieces of information needed to decide a hit -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic

/-- Each side discloses one bundle label per row and one cell label
per requested column. Only the bundle labels need to be shared across
all columns on a transcript. -/
structure Readout (I J X Y A D : Type) where
  /-- Left input's bundle label shared by all columns of a row. -/
  left : I → X → A
  /-- Right input's bundle label shared by all columns of a row. -/
  right : I → Y → A
  /-- Label disclosed by the left input at the requested cell. -/
  cell : I → J → X → D
  /-- Label disclosed by the right input at the requested cell. -/
  other : I → J → Y → D
  /-- Cell acceptance rule given both bundle labels and both cell labels. -/
  test : I → J → A → A → D → D → Prop

variable {I J X Y A D : Type} {r b a t : ℕ}

/-- The labels supplied by `x` and `y` pass the test at `(i,j)`. -/
@[expose] def Readout.hit (V : Readout I J X Y A D) (i : I) (j : J) (x : X) (y : Y) :=
  V.test i j (V.left i x) (V.right i y) (V.cell i j x) (V.other i j y)

variable [Fintype J]

/-- Number of columns in row `i` whose tests accept the input pair. -/
@[expose] def Readout.count (V : Readout I J X Y A D) (x : X) (y : Y) (i : I) :=
  (univ.filter fun j => V.hit i j x y).card

variable [Fintype X] [Fintype Y] [Fintype A] [Fintype D]

omit [Fintype X] in
private theorem Readout.joint_price (V : Readout I J X Y A D) (i : I)
    (ha : Fintype.card A ≤ 2^r) (hd : Fintype.card D ≤ 2^b) (S : Finset J) :
    Price (r + S.card*b) (fun x y => if ∀ j ∈ S, V.hit i j x y then 1 else 0) := by
  let send (x : X) : A × (S → D) := (V.left i x,fun j => V.cell i j.val x)
  let read (z : A × (S → D)) (y : Y) : ℂ :=
    if ∀ j : S, V.test i j.val z.1 (V.right i y) (z.2 j) (V.other i j.val y) then 1 else 0
  have size : Fintype.card (A × (S → D)) ≤ 2^(r + S.card*b) := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_coe,pow_add,mul_comm S.card,pow_mul]
    exact Nat.mul_le_mul ha (Nat.pow_le_pow_left hd _)
  have eq (x : X) (y : Y) : read (send x) y = (if ∀ j ∈ S, V.hit i j x y then 1 else 0) := by
    unfold read send hit
    simp only [Subtype.forall]
  simpa only [eq] using left_sig send read size

theorem Readout.price (V : Readout I J X Y A D) (i : I)
    (hj : Fintype.card J + 1 ≤ 2^a) (ha : Fintype.card A ≤ 2^r) (hd : Fintype.card D ≤ 2^b) :
    Price (r + t*(a+b)) (fun x y => (cut t (V.count x y i) : ℂ)) :=
  cut_price hj (V.hit i) (fun S _ => V.joint_price i ha hd S)

end PolylogExtractors.Mosaic

end

/-! ## Small witnesses to failure of the row expansion -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic

variable {I : Type} [LinearOrder I] {t q u v : ℕ}

/-- A long pivot path has an initial segment of exactly u pivots.
Deleting its largest row does not change any earlier test. -/
theorem pivot_prefix (e : Finset I → I → Prop) (P : I → Prop) (S : Finset I)
    (hs : u ≤ S.card) (h : ∀ i ∈ S, ready e S i ∧ P i) :
    ∃ T : Finset I, T.card = u ∧ ∀ i ∈ T, ready e T i ∧ P i := by
  induction S using Finset.induction_on_max with
  | empty => exact ⟨∅, Nat.le_antisymm (by simp) hs, h⟩
  | insert a S ha ih =>
    rcases hs.eq_or_lt with eq | lt
    · exact ⟨insert a S,eq.symm,h⟩
    have fresh : a ∉ S := fun h => lt_irrefl a (ha a h)
    rw [card_insert_of_notMem fresh] at lt
    refine ih (Nat.le_of_lt_succ lt) fun i hi => ?_
    have later := not_lt.mpr (ha i hi).le
    simpa only [ready, filter_insert, ite_eq_right later] using h i (mem_insert_of_mem hi)

variable [Fintype I]

/-- Rows with zero hits according to the count function `c`. -/
@[expose] def empties (c : I → ℕ) : Finset I := univ.filter fun i => c i = 0

end PolylogExtractors.Mosaic

end

/-! ## Hits, literals and rows of transcript tests -/

section

open Classical
open WalshRank.Gates
open WalshRank.Gates renaming phase → gatePhase

namespace PolylogExtractors.Brief

variable {X Y : Type} {L T n : ℕ} {P : X → Y → Prop}

/-- A hit is a disjoint union of at most `2^T` rectangles. -/
@[expose] def Hit (T : ℕ) (P : X → Y → Prop) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ 2^T ∧
    ∃ (A : I → X → Prop) (B : I → Y → Prop),
      (∀ x y, P x y ↔ ∃ i, A i x ∧ B i y) ∧
      ∀ x y i j, (A i x ∧ B i y) → (A j x ∧ B j y) → i = j

/-- A literal tests either a hit or its absence. -/
@[expose] def Literal (T : ℕ) (P : X → Y → Prop) : Prop :=
  Hit T P ∨ Hit T (fun x y => ¬ P x y)

/-- A disjunction of at most `2^L` literals. The empty row is false. -/
@[expose] def Row (L T : ℕ) (P : X → Y → Prop) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ 2^L ∧
    ∃ F : I → X → Y → Prop, (∀ i, Literal T (F i)) ∧
      ∀ x y, P x y ↔ ∃ i, F i x y

end PolylogExtractors.Brief

end
