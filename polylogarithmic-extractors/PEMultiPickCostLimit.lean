module

public import PEExactGridSpecified

public section
noncomputable section

/-! # Two marginal bounds imply the required regularity rectangle -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic
open Boxes

variable {X Y : Type} [Fintype X] [Fintype Y] {k v : ℕ} {p : X → ℝ} {q : Y → ℝ}

theorem joint_tail (hp : Source p k) (hq : Source q k) (A : X → Prop) (B : Y → Prop)
    (ha : wt p (univ.filter fun x => ¬ A x) ≤ 1/(2:ℝ)^(v+1))
    (hb : wt q (univ.filter fun y => ¬ B y) ≤ 1/(2:ℝ)^(v+1)) :
    chance p q (fun x y => ¬(A x ∧ B y)) ≤ 1/(2:ℝ)^v := by
  refine (chance_mono (drop_cap hp) (drop_cap hq) (E := fun x y => ¬ A x ∨ ¬ B y)
    (fun _ _ => not_and_or.mp)).trans ?_
  refine (chance_add (drop_cap hp) (drop_cap hq) (fun x _ => ¬ A x) (fun _ y => ¬ B y)).trans ?_
  have lhs : chance p q (fun x _ => ¬ A x) = wt p (univ.filter fun x => ¬ A x) := by
    simp only [chance, ← sum_mul, hq.2.1, one_mul, wt, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : A x <;> simp [h]
  have rhs : chance p q (fun _ y => ¬ B y) = wt q (univ.filter fun y => ¬ B y) := by
    rw [chance, ← sum_mul, hp.2.1, one_mul, wt, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : B y <;> simp [h]
  rw [lhs,rhs]
  refine (add_le_add ha hb).trans_eq ?_
  rw [pow_succ]
  ring

end PolylogExtractors.Mosaic

end

/-! ## Simultaneous bounds for both source histories -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic
open Tower Amplify

variable {j n e f l H k : ℕ} {P : FoldLayout j e f l}
  {U : Type} [Fintype U] {S : Finset (Cuts.State (deg j))}
  {p q : Word n → ℝ}

theorem cell_size {a : ℕ} {S : Finset (Cuts.State a)} (o : U ≃ S × Cuts.State a) :
    Fintype.card U = S.card * 2^a := by
  rw [Fintype.card_congr o,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]

theorem cell_range {a : ℕ} {S : Finset (Cuts.State a)} (o : U ≃ S × Cuts.State a) :
    Fintype.card U ≤ 2^(2*a) := by
  rw [cell_size o,two_mul,pow_add]
  refine Nat.mul_le_mul_right _ ?_
  simpa only [Cuts.State,Fintype.card_fin] using card_le_univ S

theorem GridPlan.calm (h : GridPlan P n H k)
    (o : U ≃ S × Cuts.State (deg j)) (hs : S.card ≤ emptyCount H)
    (hp : Source p (k/2/2)) (hq : Source q (k/2/2)) :
    let L := emptyCount H * missed (deg j)
    let t := walkLength (deg j) H
    chance p q (fun x y =>
      ¬ (historyRegular (cellChecks p (Mosaic.cells o P.labels)) L t x ∧
         historyRegular (cellChecks q (Mosaic.cells o P.labels)) L t y)) ≤
      1/(2:ℝ)^(deg j * emptyCount H) := by
  have ha := h.range.width
  have count := Nat.mul_le_mul_right (missed (deg j)) hs
  have names : 1+Fintype.card U ≤ 2^(3*deg j) := by
    rw [add_comm]
    exact (Nat.succ_le_succ (cell_range o)).trans
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
  have pos : 0 < walkLength (deg j) H := by
    have high := h.low
    have : 0 < H := by omega
    have : 0 < deg j := by omega
    unfold walkLength emptyCount
    positivity
  intro L t
  exact joint_tail hp hq
    (historyRegular (cellChecks p (Mosaic.cells o P.labels)) L t)
    (historyRegular (cellChecks q (Mosaic.cells o P.labels)) L t)
    (P.cell_mass o h.ca h.cd count names pos h.cells hp)
    (P.cell_mass o h.ca h.cd count names pos h.cells hq)

end PolylogExtractors.Mosaic

end

/-! ## Uniform costs at the numerical alphabet sizes -/

section

namespace PolylogExtractors.Mosaic

variable {q a s r N : ℕ} {μ π : ℝ}

theorem error_size (ha : 1 ≤ a) (hn : N ≤ 2^(2*a)) :
    6*(2*(1/(2:ℝ)^(50*a)))*N ≤ 1 := by
  have h : (N:ℝ) ≤ 2^(2*a) := by exact_mod_cast hn
  rw [← mul_div_assoc,← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ (by positivity),
    one_mul,mul_one]
  have v : (6:ℝ)*2 ≤ 2^4 := by norm_num
  refine (mul_le_mul v h (Nat.cast_nonneg _) (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

theorem combine_tiny (hc : Calibration a s μ π) (hs : 1 ≤ s) (hq : q ≤ r) :
    8*π^q + 1/(2:ℝ)^(a*r) + 1/(2:ℝ)^(a*r) ≤ 10*π^q := by
  have lo : 1/(2:ℝ)^a ≤ π := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    have : (1:ℝ) ≤ s := by exact_mod_cast hs
    linarith only [this,hc.first]
  have t : 1/(2:ℝ)^(a*r) ≤ π^q := by
    refine le_trans (b := 1/2^(a*q)) (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_left _ hq))) ?_
    simpa only [div_pow,one_pow,← pow_mul] using pow_le_pow_left₀ (by positivity) lo q
  linarith only [t]

end PolylogExtractors.Mosaic

end

/-! ## The tenfold bound for an arbitrary collection of specified rows -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic
open Tower

local notation "𝔽" => ZMod 2

/-- Square mixer with `a`-bit row and column indices and `3 * a`-bit outputs. -/
abbrev GridMixer (K : Type) [Field K] [Algebra 𝔽 K] (a e f l : ℕ) :=
  Joint.Engine K a e f l

variable {K : Type} [Field K] [Algebra 𝔽 K] {n j e f l s H k : ℕ}
    {P : FoldLayout j e f l} {p q : Word n → ℝ} {M : GridMixer K (deg j) e f l}

theorem ten_empty (plan : GridPlan P n H k) (hs : 1 ≤ s) (hh : s ≤ H)
    (good : M.Good (2*cutoff (deg j))) (hp : Source p (k/2)) (hq : Source q (k/2))
    (S : Finset (Cuts.State (deg j))) (sub : S.card ≤ emptyCount H) :
    chance p q (fun x y => ∀ i ∈ S,
      (M.readout (fineHit (deg j) s) P.labels P.labels).count x y i = 0) ≤
        10*emptyRate (deg j) s ^ S.card := by
  let a := deg j
  let U := Fin (Fintype.card (S × Cuts.State a))
  let o : U ≃ S × Cuts.State a := (Fintype.equivFin _).symm
  have ha : 80 ≤ a := plan.range.width
  have size := plan.range.normalizer (hh.trans plan.high)
  have spec := fine_calibration hs (by omega : 4 ≤ a) size
  have m : hitRate a s * Fintype.card U ≤ ↑(a*emptyCount H:ℕ) := by
    rw [cell_size o,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_mul,mul_comm,
      mul_assoc,mul_comm _ (↑(emptyCount H):ℝ)]
    exact mul_le_mul (Nat.cast_le.mpr sub) spec.upper
      (mul_nonneg (by positivity) spec.pos.le) (by positivity)
  have hpos : 1 ≤ a * emptyCount H := Nat.mul_pos (by omega) (Nat.mul_pos (by decide)
    (hs.trans hh))
  have bound : 6*(1/(2:ℝ)^(50*a))*Fintype.card U ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (by positivity) one_le_two) (by norm_num)) (by positivity))
      (error_size (by omega : 1 ≤ a) (cell_range o))
  have room := plan.panels
  have hroom := (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left (panelBits a e f l) sub)) (a * emptyCount H))
      (k/2/2)).trans room
  have key := specified (L := emptyCount H * missed a) (R := emptyCount H * missed a)
    (r := a*emptyCount H) (k' := k/2/2) (τ := 1/2^(a*emptyCount H))
    good (fineHit a s) P.labels P.labels o hp hq
    (fun i j => by rw [fine_card hs (by omega) size,hitRate,div_mul_cancel₀ _ (by positivity)])
    hpos spec.pos spec.small m (plan.range.next_cell plan.high spec) (cell_loss plan.address)
    bound (by rw [Fintype.card_fin]; exact hroom) (by positivity)
    (fun _ _ => plan.calm o sub)
  rw [Fintype.card_fin,← spec.eq] at key
  exact key.trans (combine_tiny spec hs sub)

end PolylogExtractors.Mosaic

end

/-! ## The selected set on a single input word -/

section

namespace PolylogExtractors.Mosaic
open Tower

local notation "𝔽" => ZMod 2

/-- The answer depends only on the set of rows having no hits. -/
@[expose] def emptySet {K : Type} [Field K] [Algebra 𝔽 K] {n j e f l : ℕ}
    (P : FoldLayout j e f l) (M : GridMixer K (deg j) e f l) (s : ℕ)
    (z : Word n) : Finset (Cuts.State (deg j)) :=
  empties (fun i => rowCount (fineHit (deg j) s i) (M.eval (P.labels z) i))

theorem emptySet_add {K : Type} [Field K] [Algebra 𝔽 K] {n j e f l : ℕ}
    (P : FoldLayout j e f l) (M : GridMixer K (deg j) e f l) (s : ℕ) (x y : Word n) :
    emptySet P M s (x+y) =
      empties ((M.readout (fineHit (deg j) s) P.labels P.labels).count x y) := by
  rw [emptySet,P.labels_add]
  rfl

end PolylogExtractors.Mosaic

end

/-! ## The counted empties for the same selector on every word -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

/-- Rows with no threshold hits when the mixer reads `x + y`. -/
@[expose] def zeros (P : FoldLayout j e f l) (M : Engine K (deg j) e f l)
    (s : ℕ) (x y : Word n) := emptySet P M s (x+y)

omit [LinearOrder I] [Fintype X] [Fintype Y] in
theorem zeros_test (P : FoldLayout j e f l) (M : Engine K (deg j) e f l)
    (s : ℕ) (F : X → I → Word n) (L : Y → I → Word n) (x : X) (y : Y)
    (i : I × Cuts.State (deg j)) :
    i ∈ board (atWords (zeros P M s) F L x y) ↔
      (M.readout (fineHit (deg j) s) P.labels P.labels).count
        (F x i.1) (L y i.1) i.2 = 0 := by
  rw [board_mem,atWords,zeros,emptySet_add]
  simp only [empties,mem_filter,mem_univ,true_and]

omit [Fintype X] [Fintype Y] in
theorem zeros_subset (P : FoldLayout j e f l) (M : Engine K (deg j) e f l)
    (s : ℕ) (F : X → I → Word n) (L : Y → I → Word n) (x : X) (y : Y)
    (U : Finset (I × Cuts.State (deg j))) :
    (∏ i ∈ U, clearOn P M s Prod.snd i (F x i.1) (L y i.1)) =
      if U ⊆ board (atWords (zeros P M s) F L x y) then 1 else 0 := by
  simp only [clearOn,prod_boole]
  split
  · next h =>
    exact (ite_eq_left (fun i hi => (zeros_test P M s F L x y i).mpr (h i hi))).symm
  next h =>
    exact (ite_eq_right (fun u => h fun i hi => (zeros_test P M s F L x y i).mp (u hi))).symm

omit [LinearOrder I] in
theorem Margins.total (g : Margins n (deg j) s (Fintype.card I) h)
    (r : Regime P M n s) :
    Fintype.card (I × Cuts.State (deg j)) ≤ 2^(2*deg j) ∧
    Fintype.card (I × Cuts.State (deg j)) * emptyRate (deg j) s ≤ (400:ℝ)*h := by
  rw [Fintype.card_prod,Fintype.card_fin, two_mul, pow_add]
  constructor
  · exact Nat.mul_le_mul_right _ ((Nat.le_add_left _ 1).trans g.label_bits)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]
  refine (mul_le_mul_of_nonneg_left r.spec.last (Nat.cast_nonneg _)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast
    (Nat.le_of_add_right_le g.sum)) (by norm_num)

end PolylogExtractors.Mosaic.Joint

end

/-! ## A short description is unlikely on the large-degree support -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {I J X Y A : Type} [Fintype I] [Fintype X] [Fintype Y] [Zero A]
  {p : X → ℝ} {q : Y → ℝ} {f : X → I → A}
  {owner : J → I} {U : Finset J} {B m : ℕ}

/-- Each position in `U` sees its prescribed value at the owning index. -/
@[expose] def matchesAt (f : X → I → A) (owner : J → I) (x : X)
    (U : Finset J) (v : J → A) := ∀ j ∈ U, f x (owner j) = v j

omit [Fintype I] [Fintype X] [Zero A] in
theorem matches_agree {v : J → A} {x y : X}
    (hx : matchesAt f owner x U v) (hy : matchesAt f owner y U v) :
    ∀ i ∈ U.image owner, f x i = f y i := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
  exact (hx j hj).trans (hy j hj).symm

theorem thin_record (hp : Source p 0) (f : X → I → A) (owner : J → I)
    (v : J → A) (hm : m ≤ U.card) :
    (∑ x, if thin B p f x owner U ∧ matchesAt f owner x U v then p x else 0) ≤
      (1 + (Fintype.card I : ℝ)) / 2^(B*(m-Fintype.card I)) := by
  by_cases he : ∃ x, thin B p f x owner U ∧ matchesAt f owner x U v
  · obtain ⟨x,hx,hmx⟩ := he
    have bound := (le_div_iff₀ (by positivity : (0:ℝ) < 2^(B*(U.card-Fintype.card I)))).mpr hx
    refine le_trans ?_ (bound.trans (div_le_div_of_nonneg_left (by positivity)
      (by positivity) (pow_le_pow_right₀ one_le_two
        (Nat.mul_le_mul_left B (Nat.sub_le_sub_right hm _)))))
    refine sum_le_sum fun y _ => ?_
    by_cases hy : thin B p f y owner U ∧ matchesAt f owner y U v
    · rw [ite_eq_left hy,ite_eq_left (excerpt_eq.mpr (matches_agree hy.2 hmx))]
    rw [ite_eq_right hy]
    split
    · exact hp.1 y
    exact le_rfl
  push Not at he
  rw [sum_eq_zero]
  · positivity
  exact fun x _ => ite_eq_right fun h => he x h.1 h.2

theorem thin_records (hp : Source p 0) (hq : Source q 0) (f : X → I → A) (owner : J → I)
    (R : Finset (Finset J × (J → A))) (hm : ∀ v ∈ R, m ≤ v.1.card) :
    chance p q (fun x _ => ∃ v ∈ R,
      thin B p f x owner v.1 ∧ matchesAt f owner x v.1 v.2) ≤
        R.card * ((1 + (Fintype.card I : ℝ)) / 2^(B*(m-Fintype.card I))) := by
  let E (v : Finset J × (J → A)) (x : X) (_ : Y) :=
    thin B p f x owner v.1 ∧ matchesAt f owner x v.1 v.2
  apply chance_family hp hq (F := E)
  intro v hv
  unfold chance E
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (thin_record (B := B) hp f owner v.2 (hm v hv))
  intro x _
  by_cases he : thin B p f x owner v.1 ∧ matchesAt f owner x v.1 v.2 <;>
    simp only [he,true_and,↓reduceIte,hq.2.1,mul_one,sum_const_zero,mul_zero]

end PolylogExtractors.Mosaic.Joint

end

/-! ## Charge all poor positions once, before expanding the polynomial -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Amplify Tower

variable {R I X Y : Type} [LinearOrder R] [Fintype R] [Fintype I] [Fintype X] [Fintype Y]
  {j e f l n Q B m : ℕ} {p : X → ℝ} {q : Y → ℝ} {P : FoldLayout j e f l}

/-- Some `Q` rows have all subfamilies thin yet admit a poor sample. -/
@[expose] def flags (P : FoldLayout j e f l) (p : X → ℝ) (F : X → I → Word n)
    (word : R → I) (row : R → Cuts.State (deg j)) (B m Q : ℕ) (x : X) :=
  ∃ S : Finset R, S.card = Q ∧
    (∀ U ⊆ S, thin B p F x word U) ∧
    ∃ ω, nice S (deg j) ω ∧ tooMany S m
      (sparse (scan (checks P word row F p) x) (2*exceptions (deg j))) ω

theorem flags_bound (hp : Source p 0) (hq : Source q 0)
    (ba : Folded.Budget n j P.addr P.stride (markBits 1 e) (exceptions (deg j)))
    (bd : Folded.Budget n j P.data P.stride (markBits 1 (2*f*l)) (exceptions (deg j)))
    (word : R → I) (row : R → Cuts.State (deg j)) (F : X → I → Word n) :
    chance p q (fun x _ => flags P p F word row B m Q x) ≤
      ((Fintype.card R).choose Q : ℝ) * ((((Q+1)^Q * 2^(ledgerBits (deg j) e f l*Q) : ℕ) : ℝ)
        * ((1+(Fintype.card I:ℝ))/2^(B*(m-Fintype.card I)))) := by
  let E (S : Finset R) (x : X) (_ : Y) := (∀ U ⊆ S, thin B p F x word U) ∧
    ∃ ω, nice S (deg j) ω ∧ tooMany S m
      (sparse (scan (checks P word row F p) x) (2*exceptions (deg j))) ω
  refine chance_exact (F := E) hp hq ?_
  intro S hc
  obtain ⟨A,card,large,covers⟩ := ledgers hp ba bd word row F S m
  rw [hc] at card
  refine le_trans ?_ ((thin_records (B := B) hp hq F word A large).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) (by positivity)))
  refine chance_mono hp hq ?_
  rintro x y ⟨small,ω,ok,bad⟩
  obtain ⟨z,hz,sub,eq⟩ := covers x ω ok bad
  exact ⟨z,hz,small z.1 sub,eq⟩

end PolylogExtractors.Mosaic.Joint

end

/-! # A high degree event forces either a poor record or a large score -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s m Q B : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {S : Finset R}

omit [Fintype I] [Fintype X] [Fintype Y] [LinearOrder R] in
theorem retained_force (W : Finset R → X → Y → ℝ) (x : X) (y : Y)
    (hc : S.card = Q) (hm : 6*m ≤ Q)
    (bound : 1/4 ≤ (2:ℝ)^S.card * ∑ U ∈ largeParts S m, W U x y ^ 2) :
    rescue W Q x y := by
  refine rescue_subset W x y hc ?_
  rw [hc] at bound
  refine bound.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)) (by positivity))
  intro U hu
  obtain ⟨sub,large⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨sub,by omega⟩

theorem Regime.force (r : Regime P M n s)
    {word : R → I} {row : R → Cuts.State (deg j)}
    {F : X → I → Word n} {L : Y → I → Word n} {x : X} {y : Y}
    (small : Q ≤ n^8) (hg : 2 + (10*scale n)*Q ≤ lostBits (deg j)*m)
    (hm : 6*m ≤ Q) (miss : blank P M s word row F L S x y)
    (full : overflow B Q p q F L x y word S)
    (left : ¬ flags P p F word row B m Q x) (right : ¬ flags P q L word row B m Q y) :
    rescue (outcome P M s word row F L p q) Q x y := by
  obtain ⟨U,sub,hc,thin⟩ := full
  have u : blank P M s word row F L U x y := fun i hi => miss i (sub hi)
  refine retained_force _ x y hc hm (r.retain (hc.trans_le small) (by rwa [hc]) u ?_ ?_)
  · exact fun e => left ⟨U,hc,fun V hv => (thin V hv).1,e⟩
  exact fun e => right ⟨U,hc,fun V hv => (thin V hv).2,e⟩

end PolylogExtractors.Mosaic.Joint

end

/-! ## Two costs of a large batch, before the union of exceptional events -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

/-- Atom threshold in bits accounting for the full record of each sampled row. -/
@[expose] def threshold (a e f l : ℕ) := atomBits a (ledgerBits a e f l)
/-- Large batch size bounding the degree of the selection expansion. -/
@[expose] def degreeLimit (h : ℕ) := batch (bigKeep h)

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}

omit [LinearOrder I] in
theorem Regime.few_flags (r : Regime P M n s) (g : Margins n (deg j) s (Fintype.card I) h)
    (hp : Source p 0) (hq : Source q 0)
    (F : X → I → Word n) (word : R → I) (row : R → Cuts.State (deg j))
    (size : Fintype.card R ≤ 2^(2*deg j)) :
    chance p q (fun x _ => flags P p F word row (threshold (deg j) e f l)
      (bigKeep h) (degreeLimit h) x) ≤ 1/(2:ℝ)^(2*degreeLimit h) :=
  (flags_bound hp hq r.ca r.cd word row F).trans
    (flags_cost size (g.names g.big) g.label_bits
      (le_trans (by omega : 1 ≤ 204801*h+2) g.enough) (atom_room g.twice))

theorem Regime.few_rescues (r : Regime P M n s) (g : Margins n (deg j) s (Fintype.card I) h)
    (hp : Source p 0) (hq : Source q 0)
    (F : X → I → Word n) (L : Y → I → Word n)
    (sep : ∀ i k, word i = word k → row i = row k → i = k)
    (cnt : Fintype.card R * emptyRate (deg j) s ≤ (400:ℝ)*h) :
    chance p q (fun x y => Function.Injective (F x + L y) ∧
      rescue (outcome P M s word row F L p q) (degreeLimit h) x y) ≤
      1/(2:ℝ)^(2*degreeLimit h) := by
  refine rescue_bound hp hq _ r.spec.positive.le cnt g.enough ?_
  intro U hu
  have hn := g.index.large
  refine r.moment hp hq F L sep ?_ U
    ((hu.trans g.big).trans (Nat.pow_le_pow_right (by omega) (by decide)))
  rw [Fintype.card_fun]
  exact g.functions

end PolylogExtractors.Mosaic.Joint

end

/-! ## Discard all terms above the common degree bound -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}

theorem three_small {Q h : ℕ} (hb : h+1 ≤ Q) :
    1/(2:ℝ)^(2*Q)+(1/(2:ℝ)^(2*Q)+1/(2:ℝ)^(2*Q)) ≤ 1/(2:ℝ)^(2*h) := by
  rw [← add_div,← add_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show 2+2*h ≤ 2*Q by omega))
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem Regime.overflow_bound (r : Regime P M n s) (g : Margins n (deg j) s (Fintype.card I) h)
    (hp : Source p 0) (hq : Source q 0)
    (F : X → I → Word n) (L : Y → I → Word n)
    (sep : ∀ i k, word i = word k → row i = row k → i = k)
    (size : Fintype.card R ≤ 2^(2*deg j))
    (cnt : Fintype.card R * emptyRate (deg j) s ≤ (400:ℝ)*h)
    (S : X → Y → Finset R) (miss : ∀ x y, blank P M s word row F L (S x y) x y) :
    chance p q (fun x y => Function.Injective (F x + L y) ∧
      overflow (threshold (deg j) e f l) (degreeLimit h) p q F L x y word (S x y)) ≤
        1/(2:ℝ)^(2*h) := by
  have left := r.few_flags g hp hq F word row size
  have right := r.few_flags g hq hp L word row size
  rw [chance_swap] at right
  have rescueCost := r.few_rescues g hp hq F L sep cnt
  have room : h+1 ≤ degreeLimit h := le_trans (by omega : h+1 ≤ 204801*h+2) g.enough
  refine le_trans (chance_three hp hq left right rescueCost ?_) (three_small room)
  rintro x y ⟨inj,large⟩ hL hR
  have pos : 0 < bigKeep h := Nat.mul_pos (by decide) g.positive
  exact ⟨inj,r.force g.big (g.room pos) (batch_reserve _) (miss x y) large hL hR⟩

end PolylogExtractors.Mosaic.Joint

end

/-! ## The common event also enforces the total degree cutoff -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

theorem Regime.all_zeros [Fintype K] {C : ℕ} (r : Regime P M n s)
    (cost : PoolCost C) (g : Margins n (deg j) s (Fintype.card I) h)
    (hp : Source p 0) (hq : Source q 0) (F : X → I → Word n) (L : Y → I → Word n)
    (N : ℕ) :
    ∃ valid : X → Y → Prop,
      chance p q (fun x y => Function.Injective (F x + L y) ∧ ¬ valid x y) ≤ 1/(2:ℝ)^h ∧
      (∀ x y, valid x y → ¬ overflow (threshold (deg j) e f l) (degreeLimit h)
        p q F L x y Prod.fst (board (atWords (zeros P M s) F L x y))) ∧
      ∀ S : Finset (I × Cuts.State (deg j)), S.card ≤ N →
        pricedOn valid (shortCost C (deg j) e f l h N)
          (fun x y => if S ⊆ board (atWords (zeros P M s) F L x y) then 1 else 0) := by
  let R' := I × Cuts.State (deg j)
  let : LinearOrder (I × Cuts.State (deg j)) := LinearOrder.lift' toLex toLex.injective
  have sep (i t : R') : i.1 = t.1 → i.2 = t.2 → i = t := Prod.ext
  obtain ⟨size,cnt⟩ := g.total r
  obtain ⟨good,err,fit⟩ := r.short_products cost g hp hq F L sep size N
  let V (x : X) (y : Y) := board (atWords (zeros P M s) F L x y)
  have hi := r.overflow_bound g hp hq F L sep size cnt V
    (fun x y i hit => (zeros_test P M s F L x y i).mp hit)
  let safe (x : X) (y : Y) := ¬ overflow (threshold (deg j) e f l) (degreeLimit h)
    p q F L x y Prod.fst (V x y)
  refine ⟨fun x y => good x y ∧ safe x y,?_,fun _ _ h => h.2,?_⟩
  · refine le_trans (chance_mono hp hq ?_)
      ((chance_add hp hq _ _).trans ((add_le_add err hi).trans ?_))
    · rintro x y ⟨d,no⟩
      by_cases a : good x y
      · exact Or.inr ⟨d,Classical.byContradiction fun b => no ⟨a,b⟩⟩
      exact Or.inl ⟨d,a⟩
    rw [← add_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
      show (3:ℝ)+1 = 2^2 by norm_num,← pow_add]
    exact pow_le_pow_right₀ one_le_two (by have := g.sum; omega)
  intro S hs
  obtain ⟨A,price,eq⟩ := fit S hs
  refine ⟨A,price,fun x y h => (eq x y h.1).trans ?_⟩
  exact zeros_subset P M s F L x y S

end PolylogExtractors.Mosaic.Joint

end

/-! ## Combining the estimates for distinct word lists -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {X Y I A W : Type} [LinearOrder I] [Fintype I]
  [Fintype X] [Fintype Y] [Fintype A] [AddCommGroup A]
  {p : X → ℝ} {q : Y → ℝ} {a H L : ℕ}

/-- A solver for the distinct case is required to succeed on the event of
injectivity. Its input laws are still independent and have not been conditioned. -/
@[expose] def onDistinct (p : X → ℝ) (q : Y → ℝ)
    (σ : A → W) (f : X → I → A) (g : Y → I → A) (w : I → W) (h L : ℕ) : Prop :=
  ∃ M : X → Y → ℂ, Price L M ∧
    chance p q (fun x y => Function.Injective (f x + g y) ∧
      M x y ≠ (if ∀ i, σ ((f x + g y) i) = w i then 1 else 0)) ≤ 1/(2:ℝ)^h

theorem reduce_distinct (hp : Source p 0) (hq : Source q 0)
    (σ : A → W) (f : X → I → A) (g : Y → I → A) (w : I → W)
    (hi : Fintype.card (I → I) ≤ 2^a) (hs : Fintype.card I ≤ a)
    (solve : ∀ S : Finset I, onDistinct p q σ
      (fun x i => f x (i : S).val) (fun y i => g y (i : S).val)
      (fun i => w (i : S).val) (H+a+1) L) :
    ∃ M : X → Y → ℂ, Price (a + (a+(H+a+1)+L)) M ∧
      chance p q (fun x y =>
        M x y ≠ (if ∀ i, σ ((f x + g y) i) = w i then 1 else 0)) ≤ 1/(2:ℝ)^H := by
  let h := H+a+1
  unfold onDistinct at solve
  choose M hM using solve
  let err (S : Finset I) (x : X) (y : Y) :=
    Function.Injective (fun i : S => (f x + g y) i.val) ∧
      M S x y ≠ (if ∀ i : S, σ ((f x + g y) i.val) = w i.val then 1 else 0)
  let F (S : Finset I) (x : X) (y : Y) := compareTest p f g h w S x y * M S x y
  have hc : (univ : Finset (Finset I)).card ≤ 2^a := by
    rw [card_univ,Fintype.card_finset]
    exact Nat.pow_le_pow_right (by decide) hs
  refine ⟨fun x y => ∑ S, F S x y,Price.sum univ F hc
    (fun S _ => (compare_price hp f g h w S hi).mul (hM S).1),?_⟩
  have bound := chance_family hp hq (F := err) (S := univ) (b := 1/2^h)
    (fun S _ => (hM S).2)
  have miss := mismatch_bound hp hq f g h hi
  apply le_trans _ ((chance_add hp hq (mismatch p f g h)
    (fun x y => ∃ S ∈ univ, err S x y)).trans _)
  · refine chance_mono hp hq fun x y hn => ?_
    by_contra! good
    apply hn
    have eq : (∑ S, F S x y) =
        ∑ S, partitionTest (f x + g y) w S * M S x y :=
      sum_congr rfl fun S _ => congrArg (· * M S x y) (compare_exact good.1 w S)
    refine eq.trans (partition_sum _ _ σ (fun S => M S x y) ?_)
    refine fun S inj => ?_
    by_contra hm
    exact good.2 S (mem_univ _) ⟨inj,hm⟩
  refine le_trans (add_le_add miss (bound.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc : (_ : ℝ) ≤ (2:ℝ)^a) (by positivity)))) ?_
  unfold h
  rw [← mul_add,← two_mul,← mul_assoc,← pow_succ,← mul_div_assoc,mul_one,
    show H+a+1 = a+1+H by omega,pow_add _ (a+1)]
  exact le_of_eq (by field_simp)

end PolylogExtractors.Mosaic.Joint

end

/-! ## Simultaneous prescribed lists on the distinct-label event -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

/-- Pack the first `v` empty row indices, returning zero if too few exist. -/
@[expose] def packed (P : FoldLayout j e f l) (M : Engine K (deg j) e f l)
    (s v : ℕ) (z : Word n) := packRows v (emptySet P M s z)

/-- Bound on `sumCost` for at most `h` words and at most `h` selected rows in total. -/
@[expose] def chargeSum (a h B Q k : ℕ) :=
  (a+1)*h + ((2*a+1)*Q + ((a+1)*h +
    (h + 2*(B*Q + (3*(a+1)+2)*h)) + k))

theorem bound_sum {I : Type} [Fintype I] {a v B Q k h : ℕ}
    (ht : Fintype.card I ≤ h) (hv : Fintype.card I * v ≤ h) :
    sumCost I a v B Q k ≤ chargeSum a h B Q k := by
  unfold sumCost chargeSum seriesCost budget
  rw [mul_assoc _ v,mul_comm v,two_mul (B*Q+_)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hv) (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_left _ ht)
      (Nat.add_le_add ht (Nat.add_le_add
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _)
        (Nat.add_le_add_left (Nat.mul_le_mul_left _ ht) _)))) _) _)

/-- Logarithmic rank budget for testing prescribed packed outputs on distinct sums. -/
@[expose] def testCost (C a e f l h : ℕ) := chargeSum a h (threshold a e f l) (degreeLimit h)
  (shortCost C a e f l h (h+degreeLimit h))

theorem Regime.packed_distinct [Fintype K] {C v : ℕ} (r : Regime P M n s)
    (cost : PoolCost C) (g : Margins n (deg j) s (Fintype.card I) h)
    (hp : Source p 0) (hq : Source q 0) (F : X → I → Word n) (L : Y → I → Word n)
    (hv : v ≤ s) (w : I → Word (v*deg j)) :
    onDistinct p q (packed P M s v) F L w h (testCost C (deg j) e f l h) := by
  have ht : Fintype.card I*s ≤ h := Nat.le_of_add_right_le g.sum
  have hi := (Nat.le_add_left _ 1).trans g.label_bits
  have v' := (Nat.mul_le_mul_left _ hv).trans ht
  have i' := (Nat.le_mul_of_pos_right (Fintype.card I)
    (le_trans (by decide) (g.index.width.trans g.low))).trans ht
  obtain ⟨good,err,safe,pool⟩ := r.all_zeros cost g hp hq F L (h+degreeLimit h)
  have fit := selection_price hp hq w hi safe
    (fun U hu => (pool U (hu.trans (Nat.add_le_add_right v' _))).agree
      (by intro x y _; split_ifs <;> rfl))
  obtain ⟨A,pr,eq⟩ := fit.mono (bound_sum i' v')
  refine ⟨A,pr,(chance_mono hp hq ?_).trans err⟩
  rintro x y ⟨inj,ne⟩
  refine ⟨inj,fun gh => ne ((eq x y gh).trans ?_)⟩
  unfold answers atWords packed zeros
  simp only [Pi.add_apply]
  split_ifs <;> rfl

end PolylogExtractors.Mosaic.Joint

end

/-! ## Passing from distinct sums to arbitrary labels -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

/-- Logarithmic rank budget after grouping equal sums and comparing their requested outputs. -/
@[expose] def recombineCost (C a e f l H : ℕ) :=
  H + (H + (H+H+1) + testCost C a e f l (H+H+1))

theorem Margins.of_subset {a T t H : ℕ} (index : IndexRange n a)
    (width : batchScale*scale n ≤ a) (low : a ≤ s) (high : s ≤ n)
    (ht : 1 ≤ T) (hn : T ≤ n) (hh : T*s ≤ H) (cheap : H < T*n) (sub : t ≤ T) :
    Margins n a s t (H+H+1) := by
  have ha := index.width
  have base := (Nat.le_mul_of_pos_left s ht).trans hh
  refine ⟨index,width,low,high,sub.trans hn,by omega,?_,?_⟩
  · have z := (Nat.mul_le_mul_right s sub).trans hh
    omega
  have n0 := index.large
  have h1 := cheap.trans_le (Nat.mul_le_mul_right n hn)
  have h2 := Nat.mul_le_mul_left (n*n) (show 2 ≤ n by omega)
  rw [pow_succ,sq]
  omega

theorem Regime.solveSubset [Fintype K] {C v H : ℕ} (r : Regime P M n s)
    (cost : PoolCost C) (width : batchScale*scale n ≤ deg j)
    (hp : Source p 0) (hq : Source q 0) (F : X → I → Word n) (L : Y → I → Word n)
    (hv : v ≤ s) (w : I → Word (v*deg j)) (ht : 1 ≤ Fintype.card I)
    (hn : Fintype.card I ≤ n) (hh : Fintype.card I*s ≤ H) (cheap : H < Fintype.card I*n) :
    ∀ U : Finset I, onDistinct p q (packed P M s v)
      (fun x i => F x (i : U).val) (fun y i => L y (i : U).val)
      (fun i => w (i : U).val) (H+H+1) (testCost C (deg j) e f l (H+H+1)) := by
  intro U
  have sub : Fintype.card U ≤ Fintype.card I := by rw [Fintype.card_coe]; exact card_le_univ _
  exact r.packed_distinct (I := ↥U) (v := v) (h := H+H+1) cost
    (Margins.of_subset r.hk width r.low r.high ht hn hh cheap sub) hp hq
      (fun x i => F x i.val) (fun y i => L y i.val) hv (fun i => w i.val)

end PolylogExtractors.Mosaic.Joint

end

/-! # Unconditional approximation of the prescribed list -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint
open Tower

variable {R I X Y K : Type} [Field K] [Algebra (ZMod 2) K] [LinearOrder I] [Fintype I]
  [LinearOrder R] [Fintype R] [Fintype X] [Fintype Y]
  {j e f l n s h m : ℕ} {P : FoldLayout j e f l} {M : Engine K (deg j) e f l}
  {p : X → ℝ} {q : Y → ℝ} {word : R → I} {row : R → Cuts.State (deg j)}
  {F : X → I → Word n} {L : Y → I → Word n} {S : Finset R}

theorem Regime.recombine [Fintype K] {C v H : ℕ} (r : Regime P M n s)
    (cost : PoolCost C) (width : batchScale*scale n ≤ deg j)
    (hp : Source p 0) (hq : Source q 0) (F : X → I → Word n) (L : Y → I → Word n)
    (hv : v ≤ s) (w : I → Word (v*deg j)) (ht : 1 ≤ Fintype.card I)
    (hn : Fintype.card I ≤ n) (hh : Fintype.card I*s ≤ H) (cheap : H < Fintype.card I*n) :
    ∃ A : X → Y → ℂ, Price (recombineCost C (deg j) e f l H) A ∧
      chance p q (fun x y => A x y ≠
       (if ∀ i, packed P M s v ((F x + L y) i) = w i then 1 else 0)) ≤ 1/(2:ℝ)^H := by
  have hi : Fintype.card I ≤ 2^deg j := hn.trans (by
    simpa only [pow_one] using r.hk.reserve_le (by decide : 1 ≤ 20))
  have size : Fintype.card (I → I) ≤ 2^H := by
    rw [Fintype.card_fun]
    refine (Nat.pow_le_pow_left hi _).trans ?_
    rw [← pow_mul,mul_comm]
    exact Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul_left _ r.low).trans hh)
  have small := (Nat.le_mul_of_pos_right (Fintype.card I)
    ((le_trans (by decide) r.hk.width).trans r.low)).trans hh
  unfold recombineCost
  obtain ⟨A,costA,err⟩ := reduce_distinct (H := H) (L := testCost C (deg j) e f l (H+H+1))
    hp hq (packed P M s v) F L w size small (r.solveSubset cost width hp hq F L hv w ht hn hh cheap)
  refine ⟨A,costA,(chance_mono hp hq ?_).trans err⟩
  intro x y bad eq
  apply bad
  rw [eq]
  split_ifs <;> rfl

end PolylogExtractors.Mosaic.Joint

end

/-! ## The folded stride and the interpolation degree -/

section

namespace PolylogExtractors.Mosaic
open Tower

variable {n j a d l e u : ℕ}

/-- Folded stride rounded down after reserving a `tagSlack / 64` fraction. -/
@[expose] def gridStride (a : ℕ) : ℕ := ⌊(1-tagSlack/64)*(a:ℝ)⌋₊

theorem IndexRange.stride (h : IndexRange n a) :
    (1-tagSlack/32)*(a:ℝ) ≤ gridStride a ∧ gridStride a + 3*lostBits a ≤ a := by
  have lower := Nat.lt_floor_add_one ((1-tagSlack/64)*(a:ℝ))
  have upper := Nat.floor_le (show 0 ≤ (1-tagSlack/64)*(a:ℝ) from
    mul_nonneg (by norm_num [tagSlack]) (Nat.cast_nonneg _))
  have big : (2*slackDen:ℕ) ≤ (a:ℝ) := by exact_mod_cast h.scale
  have part : (lostBits a:ℝ)*(slackDen:ℝ) ≤ (a:ℝ) := by
    exact_mod_cast Nat.div_mul_le_self a slackDen
  unfold gridStride
  unfold tagSlack at *
  unfold slackDen at big part
  constructor
  · push_cast at big
    linarith only [lower,big]
  have bound : (⌊(1-1/(3:ℝ)^36/64)*(a:ℝ)⌋₊:ℝ) + 3*lostBits a ≤ (a:ℝ) := by
    push_cast at part
    linarith only [upper,part,Nat.cast_nonneg (α := ℝ) (lostBits a)]
  exact_mod_cast bound

theorem IndexRange.room (h : IndexRange n a) (he : l*a = e)
    (len : 318*(a:ℝ) ≤ tagSlack*e) (hd : 1 ≤ d) :
    a + markBits d e < gridStride a * (d*l) := by
  have pos : 0 ≤ 1-tagSlack/16 := by norm_num [tagSlack]
  have ceil := Nat.ceil_lt_add_one (show 0 ≤ (1-tagSlack/16)*(d:ℝ)*e by positivity)
  have base := mul_le_mul_of_nonneg_right h.stride.1 (Nat.cast_nonneg (α := ℝ) (d*l))
  have prod : ((d*l:ℕ):ℝ)*a = (d:ℝ)*e := by exact_mod_cast (mul_assoc d l a).trans (by rw [he])
  rw [mul_assoc, mul_comm (a:ℝ), prod] at base
  have width : (1:ℝ) ≤ a := by exact_mod_cast (le_trans (by decide : 1 ≤ 80) h.width)
  have more := mul_le_mul_of_nonneg_left
    (show (e:ℝ) ≤ d*(e:ℝ) by exact_mod_cast Nat.le_mul_of_pos_left e hd)
    (show 0 ≤ tagSlack by norm_num [tagSlack])
  have ht : (a:ℝ) + markBits d e < (gridStride a:ℝ)*↑(d*l) := by
    unfold markBits
    linarith only [base,more,ceil,len,width]
  exact_mod_cast ht

end PolylogExtractors.Mosaic

end

/-! ## Integer budgets for all four folded projections -/

section

namespace PolylogExtractors.Mosaic
open Tower

variable {n a j d e l : ℕ}

theorem IndexRange.degreeBound (h : IndexRange n a) (hl : l ≤ n^3) :
    gridStride a * l * 2^gridStride a * q (level n) ≤ exceptions a := by
  have big := h.large
  have qu : q (level n) ≤ n^2 := by
    have hi := Tower.small n
    unfold deg at hi
    have cap := Nat.mul_le_mul_right n (by omega : 8 ≤ n)
    rw [sq]
    omega
  have cost : gridStride a * l * q (level n) ≤ 2^lostBits a := by
    calc
      _ ≤ n * n^3 * n^2 := Nat.mul_le_mul
        (Nat.mul_le_mul (by have := h.stride.2; have := h.small; omega) hl) qu
      _ = n^6 := by ring
      _ ≤ n^20 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := h.reserve
  rw [mul_right_comm,exceptions]
  apply (Nat.mul_le_mul_right _ cost).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := h.stride.2; omega)

theorem IndexRange.budget (h : IndexRange n (deg j)) (he : l*deg j = e)
    (len : 318*(deg j:ℝ) ≤ tagSlack*e) (hl : l ≤ n)
    (hd : 1 ≤ d) (ds : d ≤ n^2) :
    Folded.Budget n j (d*l) (gridStride (deg j)) (markBits d e) (exceptions (deg j)) := by
  have room := h.room he len hd
  refine ⟨Nat.pos_of_mul_pos_right (by omega : 0 < gridStride (deg j) * (d*l)),
    by have := h.stride.2; omega,room,h.degreeBound ?_⟩
  rw [show (3:ℕ) = 2+1 by decide, pow_succ]
  exact Nat.mul_le_mul ds hl

theorem bundle_price (ha : 1 ≤ a) : bundleCount a ≤ 25800 * 3^36 * a := by
  have b := Nat.mul_le_mul_right (3^36)
    (Nat.mul_le_mul_left 200 (by unfold cutoff; omega : cutoff a ≤ 129*a))
  exact b.trans_eq (by ring)

theorem IndexRange.bundle (h : IndexRange n a) :
    1 ≤ bundleCount a ∧ bundleCount a ≤ n^2 := by
  have ha := h.width
  have low : 25800 * 3^36 ≤ n := by
    have hh : 3*slackDen ≤ a := by
      by_contra! bad
      have l : lostBits a < 3 :=
        (Nat.div_lt_iff_lt_mul den_pos).mpr bad
      have small := h.reserve.trans (Nat.pow_le_pow_right (by decide) (by omega : lostBits a ≤ 2))
      have := h.large
      exact absurd small (by have := Nat.le_self_pow (show 20 ≠ 0 by decide) n; omega)
    exact (by unfold slackDen at hh; omega : 25800 * 3^36 ≤ a).trans h.small
  rw [sq]
  exact ⟨by unfold bundleCount cutoff; omega,
    (bundle_price (by omega)).trans (Nat.mul_le_mul low h.small)⟩

end PolylogExtractors.Mosaic

end

/-! ## Quadratic costs in the row width -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {a b e f l h x y u v s t : ℕ}

theorem combine_sum (hx : x ≤ s*u) (hy : y ≤ t*u) : x+y ≤ (s+t)*u := by
  rw [add_mul]
  exact Nat.add_le_add hx hy

theorem combine_product (hx : x ≤ s*u) (hy : y ≤ t*v) : x*y ≤ (s*t)*(u*v) :=
  (Nat.mul_le_mul hx hy).trans_eq (by ring)

theorem fixed_cost (n : ℕ) (hu : 1 ≤ u) : n ≤ n*u := Nat.le_mul_of_pos_right _ hu

theorem unit_cost (n : ℕ) : n ≤ 1*n := by rw [one_mul]

theorem scale_cost (k : ℕ) (hx : x ≤ s*u) : k*x ≤ k*s*u := by
  rw [mul_assoc]
  exact Nat.mul_le_mul_left k hx

theorem square_cost (ha : 1 ≤ a) (hx : x ≤ s*a) : x ≤ s*(a*a) :=
  hx.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ ha))

/-- Positive index width `a` with at most `b * a` panel sites and at most `b * a` bits per site. -/
structure RateCard (b a e f l : ℕ) : Prop where
  pos : 1 ≤ a
  bundle : bundleCount a ≤ b*a
  data : siteBits e f l ≤ b*a

/-- Coefficient of a² bounding the record size for one sampled row. -/
@[expose] def ledgerRate (b : ℕ) := b*b + (1+b+1)*20 + (1+(b+1)+2)
/-- Coefficient of a² bounding the truncated inclusion-exclusion test on one row. -/
@[expose] def cutRate (b : ℕ) := b*b + 129*(1+1+b)
/-- Coefficient of a² covering the atom threshold derived from the record size. -/
@[expose] def thresholdRate (b : ℕ) := 2*ratio*(ledgerRate b+4+2)

theorem RateCard.panel (r : RateCard b a e f l) : panelBits a e f l ≤ b*b*(a*a) :=
  combine_product r.bundle r.data

theorem RateCard.cut (r : RateCard b a e f l) : cutPrice a e f l ≤ cutRate b*(a*a) :=
  combine_sum r.panel (combine_product (by unfold cutoff; have := r.pos; omega :
    cutoff a ≤ 129*a) (combine_sum (combine_sum (unit_cost a) (fixed_cost 1 r.pos)) r.data))

theorem RateCard.ledger (r : RateCard b a e f l) :
    ledgerBits a e f l ≤ ledgerRate b*(a*a) := by
  have one := fixed_cost 1 r.pos
  have left := combine_sum (combine_sum (unit_cost a) r.data) one
  exact combine_sum (combine_sum r.panel (combine_product left le_rfl))
    (square_cost r.pos (combine_sum (combine_sum (unit_cost a) (combine_sum r.data one))
      (fixed_cost 2 r.pos)))

theorem RateCard.limit (r : RateCard b a e f l) :
    threshold a e f l ≤ thresholdRate b*(a*a) :=
  scale_cost (2*ratio) (combine_sum (combine_sum r.ledger
    (square_cost r.pos (show 4*a ≤ 4*a from le_rfl))) (fixed_cost 2 (Nat.mul_pos r.pos r.pos)))

end PolylogExtractors.Mosaic.Joint

end

/-! ## The panel load and the number of record exchanges -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {a h x y u v s t : ℕ}

theorem combine_rev (hx : x ≤ s*u) (hy : y ≤ t*v) : x*y ≤ (s*t)*(v*u) :=
  (combine_product hx hy).trans_eq (by rw [mul_comm u v])

theorem raise_price (ha : 1 ≤ a) (hx : x ≤ s*h) : x ≤ s*(h*(a*a)) :=
  hx.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.mul_pos ha ha)))

/-- Large batch size per bit of precision. -/
@[expose] def degreeRate := ratio*1048576
/-- Number of rows budgeted per precision bit including the large batch. -/
@[expose] def lengthRate := 1+degreeRate
/-- Multiplier bounding small batch size times index width per precision bit. -/
@[expose] def miniRate := ratio*(1024*4)
/-- Row slots per precision bit budgeted for repeated small batches. -/
@[expose] def roundsRate := ratio*lengthRate + miniRate

theorem length_cost (h : ℕ) : h + degreeLimit h ≤ lengthRate*h :=
  combine_sum (unit_cost h) (le_of_eq (show degreeLimit h = degreeRate*h by
    unfold degreeLimit degreeRate batch bigKeep; rw [mul_assoc]))

theorem mini_cost (ha : 1 ≤ a) (hh : a ≤ h) :
    a*batch (smallKeep a h) ≤ miniRate*h := by
  have b := (pivot_counts ha hh).2
  have z := (Nat.mul_le_mul_right (pivotCount a h) (Nat.le_succ a)).trans b
  unfold batch smallKeep miniRate
  rw [mul_left_comm a ratio,mul_left_comm a 1024]
  exact scale_cost _ (scale_cost _ z)

theorem mini_short (ha : 1 ≤ a) (hh : a ≤ h) :
    batch (smallKeep a h) ≤ miniRate*h :=
  (Nat.le_mul_of_pos_left _ ha).trans (mini_cost ha hh)

theorem rounds_cost (ha : 1 ≤ a) (hh : a ≤ h) :
    let m := smallKeep a h
    let N := h + degreeLimit h
    (N/m+1)*batch m ≤ roundsRate*h := by
  intro m N
  rw [add_mul,one_mul]
  refine combine_sum ?_ (mini_short ha hh)
  unfold batch
  rw [mul_left_comm (N/m)]
  exact scale_cost ratio ((Nat.div_mul_le_self N m).trans (length_cost h))

end PolylogExtractors.Mosaic.Joint

end

/-! ## A single rate for every patch and the final groups -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {a b e f l h C D : ℕ}

/-- Cost coefficient for disclosing both panels and testing the remaining group. -/
@[expose] def bundleRate (C b : ℕ) :=
  b*b*miniRate + b*b*miniRate + C*(2+3*miniRate)*3*(3+b)
/-- Cost coefficient for sending pivot panels and optional list indices. -/
@[expose] def indexRate (b : ℕ) := b*b*4 + lengthRate*(b*b+1+1)
/-- Cost coefficient for successive record exchanges and a final test of rate `D`. -/
@[expose] def patchRate (b D : ℕ) := lengthRate + ((1+ledgerRate b+1)*roundsRate+D)

theorem RateCard.groups (r : RateCard b a e f l) (hh : a ≤ h) :
    groupCost C a e f l h ≤ bundleRate C b*(h*(a*a)) := by
  have z := combine_rev r.panel (mini_short r.pos hh)
  have k : 3*a*batch (smallKeep a h) ≤ 3*miniRate*h := by
    rw [mul_assoc 3 a]
    exact scale_cost 3 (mini_cost r.pos hh)
  have p := combine_sum (show 2*h ≤ 2*h from le_rfl) k
  have d := combine_sum (show 3*a ≤ 3*a from le_rfl) r.data
  refine combine_sum (combine_sum z z) ?_
  rw [← mul_assoc h a]
  exact combine_product (combine_product (scale_cost C p) le_rfl) d

theorem RateCard.names (r : RateCard b a e f l) (hh : a ≤ h) :
    indices a e f l (pivotCount a h) (h+degreeLimit h) ≤ indexRate b*(h*(a*a)) := by
  have piv : pivotCount a h ≤ 4*h :=
    (Nat.le_mul_of_pos_left _ (show 0 < a+1 by omega)).trans (pivot_counts r.pos hh).2
  have one := fixed_cost 1 (Nat.mul_pos r.pos r.pos)
  exact combine_sum (combine_rev r.panel piv)
    (combine_product (length_cost h) (combine_sum (combine_sum r.panel one) one))

theorem RateCard.patches (r : RateCard b a e f l) (hh : a ≤ h) {z : ℕ}
    (hz : z ≤ D*(h*(a*a))) :
    let m := smallKeep a h
    let N := h + degreeLimit h
    patchCost a e f l m (N / m + 1) N z ≤ patchRate b D*(h*(a*a)) := by
  intro m N
  refine combine_sum (raise_price r.pos (length_cost h)) (combine_sum ?_ hz)
  have quote : quoteBits a e f l (batch m)+1 ≤
      ((1+ledgerRate b+1)*(a*a))*batch m := by
    rw [add_mul (1+ledgerRate b),add_mul]
    have one := fixed_cost 1 (Nat.mul_pos r.pos r.pos)
    have pos : 0 < m := by unfold m smallKeep pivotCount; positivity
    exact Nat.add_le_add (Nat.mul_le_mul_right _
      (combine_sum (square_cost r.pos (unit_cost _)) r.ledger))
      (one.trans (Nat.le_mul_of_pos_right _ (batch_pos pos)))
  refine le_trans (Nat.mul_le_mul_left _ quote) ?_
  rw [mul_left_comm (N/m+1)]
  exact combine_rev le_rfl (rounds_cost r.pos hh)

end PolylogExtractors.Mosaic.Joint

end

/-! ## Uniform rank coefficients for the event of prescribed answers -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic.Joint

variable {a b e f l h C H : ℕ}

/-- Combined rate for both sides' index records and corrections. -/
@[expose] def restRate (C b : ℕ) := 2*indexRate b + 2*patchRate b (bundleRate C b)
/-- Coefficient bounding short products of row indicators in units of h·a². -/
@[expose] def rowRate (C b : ℕ) :=
  lengthRate + (lengthRate*(cutRate b+2) +
    (lengthRate+(bundleRate C b + lengthRate*cutRate b)) + restRate C b)

theorem RateCard.row (r : RateCard b a e f l) (hh : a ≤ h) :
    shortCost C a e f l h (h+degreeLimit h) ≤ rowRate C b*(h*(a*a)) := by
  have names := r.names hh
  have pools := r.groups (C := C) hh
  have patches := r.patches hh pools
  have len := length_cost h
  have l := raise_price r.pos len
  have cut := combine_sum r.cut (fixed_cost 2 (Nat.mul_pos r.pos r.pos))
  exact combine_sum l (combine_sum (combine_sum (combine_product len cut)
    (combine_sum l (combine_sum pools (combine_product len r.cut))))
      (combine_sum (scale_cost 2 names) (scale_cost 2 patches)))

/-- Coefficient bounding the packed output test on distinct sums in units of h·a². -/
@[expose] def totalRate (C b : ℕ) :=
  2*1 + (3*degreeRate +
    (2*1 + (1 + 2*(thresholdRate b*degreeRate + 8*1)) + rowRate C b))

theorem RateCard.total (r : RateCard b a e f l) (hh : a ≤ h) :
    testCost C a e f l h ≤ totalRate C b*(h*(a*a)) := by
  have ha := r.pos
  have y := square_cost ha (show a+1 ≤ 2*a by omega)
  have z := square_cost ha (show 2*a+1 ≤ 3*a by omega)
  have w := square_cost ha (show 3*(a+1)+2 ≤ 8*a by omega)
  have len : degreeLimit h ≤ degreeRate*h := by
    unfold degreeLimit degreeRate batch bigKeep
    rw [mul_assoc]
  have u := combine_rev y (unit_cost h)
  exact combine_sum u (combine_sum (combine_rev z len) (combine_sum
    (combine_sum u (combine_sum (raise_price ha (unit_cost h)) (scale_cost 2
      (combine_sum (combine_rev r.limit len) (combine_rev w (unit_cost h)))))) (r.row hh)))

/-- Coefficient bounding recombination for arbitrary sums in units of H·a². -/
@[expose] def finalRate (C b : ℕ) := 1+(1+3+totalRate C b*3)

theorem RateCard.final (r : RateCard b a e f l) (hh : a ≤ H) :
    recombineCost C a e f l H ≤ finalRate C b*(H*(a*a)) := by
  have ha := r.pos
  have x := raise_price ha (unit_cost H)
  have y : H+H+1 ≤ 3*H := by omega
  refine combine_sum x (combine_sum (combine_sum x (raise_price ha y)) ?_)
  refine (r.total (C := C) (show a ≤ H+H+1 by omega)).trans ?_
  rw [mul_assoc (totalRate C b) 3,← mul_assoc 3 H]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ y)

end PolylogExtractors.Mosaic.Joint

end
