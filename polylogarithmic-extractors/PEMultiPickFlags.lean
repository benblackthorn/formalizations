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
      ¬ (history_regular (cellChecks p (Mosaic.cells o P.labels)) L t x ∧
         history_regular (cellChecks q (Mosaic.cells o P.labels)) L t y)) ≤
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
    (history_regular (cellChecks p (Mosaic.cells o P.labels)) L t)
    (history_regular (cellChecks q (Mosaic.cells o P.labels)) L t)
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

/-! ## Row safety with the explicit exceptional counts -/

section

open Classical Finset

namespace PolylogExtractors.Mosaic
open Tower Amplify

local notation "𝔽" => ZMod 2
variable {K : Type} [Field K] [Algebra 𝔽 K] {n j e f l s H k : ℕ}
    {P : FoldLayout j e f l} {M : GridMixer K (deg j) e f l}

theorem weaken_source {X : Type} [Fintype X] {p : X → ℝ} {k' : ℕ}
    (hp : Source p k) (hk : k' ≤ k) : Source p k' :=
  ⟨hp.1,hp.2.1,fun x => (hp.2.2 x).trans (one_div_le_one_div_of_le
    (by positivity) (pow_le_pow_right₀ one_le_two hk))⟩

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
