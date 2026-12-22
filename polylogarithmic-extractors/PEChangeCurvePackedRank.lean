module

public import PEChangeCurveLineSearch

public section
noncomputable section

/-! # Selecting the first active addresses in a permuted order -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Groups

open Mosaic.Joint
variable {I : Type} [LinearOrder I] {w : ℕ} {A E : Finset I} {i : I}

/-- Keep at most w entries of A in the order of their images under π. -/
@[expose] def sample (w : ℕ) (π : Equiv.Perm I) (A : Finset I) :=
  (firstRows w (A.map π.toEmbedding)).map π.symm.toEmbedding

theorem sample_card (w : ℕ) (π : Equiv.Perm I) (A : Finset I) :
    (sample w π A).card = min w A.card := by
  rw [sample,card_map,first_card,card_map]

theorem sample_mem (w : ℕ) (π : Equiv.Perm I) (A : Finset I) (i : I) :
    i ∈ sample w π A ↔ π i ∈ firstRows w (A.map π.toEmbedding) := by
  simp [sample,mem_map_equiv]

theorem sample_sub (w : ℕ) (π : Equiv.Perm I) (A : Finset I) : sample w π A ⊆ A := by
  intro i hi
  have g := first_sub _ _ ((sample_mem w π A i).mp hi)
  simpa using g

theorem sample_eq (π : Equiv.Perm I) (u : E.card ≤ w) :
    sample w π A = E ↔ ∀ i, (i ∈ E → i ∈ A) ∧
      (i ∈ A → ¬banned w (E.map π.toEmbedding) (π i)) := by
  have e : sample w π A = E ↔
      firstRows w (A.map π.toEmbedding) = E.map π.toEmbedding := by
    rw [Finset.ext_iff,Finset.ext_iff]
    constructor
    · intro b j
      obtain ⟨i,rfl⟩ := π.surjective j
      simpa [sample_mem] using b i
    intro b i
    simpa [sample_mem] using b (π i)
  rw [e,first_iff (by simpa)]
  constructor
  · rintro ⟨a,b⟩ i
    exact ⟨fun h => by simpa using a (show π i ∈ E.map π.toEmbedding by simpa),
      fun h => b (π i) (by simpa)⟩
  rintro b
  constructor
  · intro j h
    obtain ⟨i,rfl⟩ := π.surjective j
    simpa using (b i).1 (by simpa using h)
  intro j h
  obtain ⟨i,rfl⟩ := π.surjective j
  exact (b i).2 (by simpa using h)

end PolylogExtractors.ChangeCurve.Groups

end

/-! ## Symmetry of the random prefix under transposing two active positions -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Groups

open Mosaic.Joint
variable {I : Type} [Fintype I] [LinearOrder I] {w : ℕ} {A E : Finset I} {i : I}

omit [Fintype I] in
theorem swap_images {j : I} (u : i ∈ A) (v : j ∈ A) (π : Equiv.Perm I) :
    A.map (π * Equiv.swap i j).toEmbedding = A.map π.toEmbedding := by
  ext k
  obtain ⟨r,rfl⟩ := π.surjective k
  simp only [mem_map_equiv]
  change (Equiv.swap i j).symm (π.symm (π r)) ∈ A ↔ π.symm (π r) ∈ A
  rw [Equiv.symm_apply_apply,Equiv.symm_swap]
  by_cases a : r = i
  · simp [a,u,v]
  by_cases b : r = j
  · simp [b,u,v]
  simp [Equiv.swap_apply_of_ne_of_ne a b]

/-- Probability that `i` lies among the first `w` active positions under a uniform permutation. -/
@[expose] def chance (w : ℕ) (A : Finset I) (i : I) : ℝ :=
  avg (fun π : Equiv.Perm I => if i ∈ sample w π A then 1 else 0)

theorem chance_eq {j : I} (u : i ∈ A) (v : j ∈ A) (w : ℕ) :
    chance w A i = chance w A j := by
  rw [chance,chance,← Avg.reindex (Equiv.mulRight (Equiv.swap i j)) (fun π =>
    if i ∈ sample w π A then (1:ℝ) else 0)]
  apply Avg.cong
  intro π
  simp [sample_mem,swap_images u v]

theorem chance_card (u : i ∈ A) (w : ℕ) :
    A.card * chance w A i = min (w:ℝ) A.card := by
  calc
    _ = ∑ j ∈ A, chance w A j := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl (fun j v => chance_eq u v w)
    _ = avg (fun _ : Equiv.Perm I => min (w:ℝ) A.card) := by
      simp only [chance]
      rw [← Avg.sum]
      apply Avg.cong
      intro π
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sample_sub w π A)]
      simp [sample_card]
    _ = _ := Avg.const _

end PolylogExtractors.ChangeCurve.Groups

end

/-! ## Normalizing the weight of every sampled position -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Groups

open Mosaic.Joint
variable {I : Type} [Fintype I] [LinearOrder I] {w : ℕ} {A E : Finset I} {i : I}

/-- Inverse inclusion probability for active positions when the sample width is positive. -/
@[expose] def coeff (w : ℕ) (A : Finset I) : ℝ :=
  if A.card ≤ w then 1 else (A.card:ℝ)/w

omit [Fintype I] [LinearOrder I] in
theorem coeff_nonneg (w : ℕ) (A : Finset I) : 0 ≤ coeff w A := by
  unfold coeff
  split <;> positivity

omit [Fintype I] in
theorem coeff_outside (hw : 1 ≤ w) (π : Equiv.Perm I) (A : Finset I) :
    coeff w A = 1 + ((A \ sample w π A).card:ℝ)/w := by
  have h0 : (0:ℝ) < w := by exact_mod_cast hw
  rw [coeff,card_sdiff_of_subset (sample_sub _ _ _),sample_card]
  split
  · next h => simp [min_eq_right h]
  next h =>
    rw [min_eq_left (le_of_not_ge h),Nat.cast_sub (le_of_not_ge h),sub_div,
      div_self h0.ne']
    ring

theorem coeff_chance (hw : 1 ≤ w) (a : i ∈ A) : coeff w A * chance w A i = 1 := by
  have h := chance_card a w
  have ha : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨i,a⟩
  rw [coeff]
  split
  · next h' =>
      rw [min_eq_right (by exact_mod_cast h' : (A.card:ℝ) ≤ w)] at h
      exact mul_left_cancel₀ ha.ne' (by rw [one_mul,h,mul_one])
  next h' =>
    rw [min_eq_left (by exact_mod_cast le_of_not_ge h' : (w:ℝ) ≤ A.card)] at h
    rw [div_mul_eq_mul_div,h,div_self]
    exact ne_of_gt (by exact_mod_cast hw)

theorem coverage (hw : 1 ≤ w) (A : Finset I) (f : I → ℝ) :
    ∑ i ∈ A, f i = avg (fun π : Equiv.Perm I => coeff w A * ∑ i ∈ sample w π A, f i) := by
  have e (π : Equiv.Perm I) : ∑ i ∈ sample w π A, f i =
      ∑ i ∈ A, (if i ∈ sample w π A then (1:ℝ) else 0) * f i := by
    simp only [ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,
      inter_eq_right.mpr (sample_sub w π A)]
  simp only [e,Avg.cmul,Avg.sum,Avg.mulc,mul_sum]
  exact sum_congr rfl (fun i a => by rw [← mul_assoc,← chance,coeff_chance hw a,one_mul])

end PolylogExtractors.ChangeCurve.Groups

end

/-! ## Expressing weighted group deficits by tests of single activations -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Groups

open Mosaic.Joint
variable {I : Type} [Fintype I] [LinearOrder I] {w : ℕ} {A E : Finset I} {i : I}

/-- Candidate group of at most `w` positions. -/
abbrev Piece (I : Type) (w : ℕ) := {e : Finset I // e.card ≤ w}
/-- Proposed sample with an optional witness to activity outside it. -/
abbrev Test (I : Type) (w : ℕ) := Piece I w × Option I

/-- The first active positions in permuted order, with the width bound attached. -/
@[expose] def chosen (w : ℕ) (π : Equiv.Perm I) (A : Finset I) : Piece I w :=
  ⟨sample w π A, by rw [sample_card]; exact min_le_left _ _⟩

/-- The proposed sample is exact and any named outside witness is active. -/
@[expose] def runs (π : Equiv.Perm I) (g : Test I w) (A : Finset I) : Prop :=
  chosen w π A = g.1 ∧ ∀ i, g.2 = some i → i ∈ A ∧ i ∉ g.1.val

/-- Local activity conditions at `i` for the proposed sample and its optional witness. -/
@[expose] def status (π : Equiv.Perm I) (g : Test I w) (i : I) (P : Prop) :=
  ((i ∈ g.1.val → P) ∧ (P → ¬banned w (g.1.val.map π.toEmbedding) (π i))) ∧
  (g.2 = some i → P ∧ i ∉ g.1.val)

omit [Fintype I] in
theorem runs_iff (π : Equiv.Perm I) (g : Test I w) (A : Finset I) :
    runs π g A ↔ ∀ i, status π g i (i ∈ A) := by
  rw [runs,Subtype.ext_iff]
  change sample w π A = g.1.val ∧ _ ↔ _
  rw [sample_eq π g.1.property]
  exact forall_and.symm

omit [Fintype I] in
theorem runs.sub {π : Equiv.Perm I} {g : Test I w} (v : runs π g A) :
    g.1.val ⊆ A := by
  rw [← v.1]
  exact sample_sub w π A

/-- Unit weight for a sample alone and `1/w` with an outside witness. -/
@[expose] def wt (g : Test I w) : ℝ := if g.2 = none then 1 else 1/(w:ℝ)

omit [Fintype I] [LinearOrder I] in
theorem wt_bound (h : 1 ≤ w) (g : Test I w) : 0 ≤ wt g ∧ wt g ≤ 1 := by
  unfold wt
  split
  · simp
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
    (by exact_mod_cast h : (1:ℝ) ≤ w) |>.trans (by norm_num)⟩

theorem pos_coverage (hw : 1 ≤ w) (A : Finset I) (f : I → ℝ) :
    pos (∑ i ∈ A, f i) ≤
      avg (fun π : Equiv.Perm I => coeff w A * pos (∑ i ∈ sample w π A, f i)) := by
  apply max_le
  · rw [coverage hw A f]
    exact Avg.mono fun _ => mul_le_mul_of_nonneg_left (le_max_left _ _) (coeff_nonneg _ _)
  exact Avg.nonneg fun _ => mul_nonneg (coeff_nonneg _ _) (le_max_right _ _)

end PolylogExtractors.ChangeCurve.Groups

end

/-! ## Charging only one extra activation per weighted test -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Groups

open Mosaic.Joint
variable {I : Type} [Fintype I] [LinearOrder I] {w : ℕ} {A E : Finset I} {i : I}

theorem decompose (h : 1 ≤ w) (π : Equiv.Perm I) (A : Finset I)
    (f : Piece I w → ℝ) :
    coeff w A * f (chosen w π A) =
      ∑ g : Test I w, wt g * (if runs π g A then f g.1 else 0) := by
  rw [Fintype.sum_prod_type,sum_eq_single_of_mem (chosen w π A) (mem_univ _)]
  · have aux (i : I) :
        runs π (chosen w π A,some i) A ↔ i ∈ A \ sample w π A := by
      simp [runs,mem_sdiff,chosen]
    have e : runs π (chosen w π A,none) A := by simp [runs]
    rw [coeff_outside h π A,Fintype.sum_option]
    simp only [wt,ite_eq_left e,ite_true,Option.some_ne_none,ite_false,aux,mul_ite,mul_zero]
    rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
    ring
  intro j _ hj
  exact sum_eq_zero fun i _ => by rw [ite_eq_right (fun b => hj b.1.symm),mul_zero]

omit [Fintype I] in
theorem coeff_bound (h : 1 ≤ w) (A : Finset I) :
    coeff w A ≤ 1 + (A.card:ℝ)/w := by
  rw [coeff_outside h 1 A]
  exact add_le_add_right (div_le_div_of_nonneg_right
    (by exact_mod_cast card_le_card sdiff_subset) (by positivity)) _

end PolylogExtractors.ChangeCurve.Groups

end

/-! ## Transporting an affine bound across the random prefix -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Groups

open Mosaic.Joint
variable {I : Type} [Fintype I] [LinearOrder I] {w : ℕ} {A E : Finset I} {i : I}

/-- Positive part of the group sum minus the intercept and individual allowances. -/
@[expose] def debt (a : ℝ) (f r : I → ℝ) (E : Finset I) :=
  pos (∑ i ∈ E, f i) - (a + ∑ i ∈ E, r i)

theorem charge (hw : 1 ≤ w) (A : Finset I) (a : ℝ) (f r : I → ℝ) :
    pos (∑ i ∈ A, f i) - (coeff w A * a + ∑ i ∈ A, r i) ≤
    avg (fun π : Equiv.Perm I => ∑ g : Test I w, wt g *
      (if runs π g A then debt a f r g.1.val else 0)) := by
  have step (π : Equiv.Perm I) := decompose hw π A fun j => debt a f r j.val
  refine le_trans ?_ (Avg.mono fun π => (step π).le)
  simp only [debt,chosen,mul_sub,mul_add,Avg.sub,Avg.add,Avg.const]
  exact sub_le_sub (pos_coverage hw A f) (add_le_add le_rfl (coverage hw A r).ge)

theorem charge_upper (hw : 1 ≤ w) (A : Finset I) {a : ℝ} (ha : 0 ≤ a) (f r : I → ℝ) :
    pos (∑ i ∈ A, f i) - ((1 + (A.card:ℝ)/w)*a + ∑ i ∈ A, r i) ≤
    avg (fun π : Equiv.Perm I => ∑ g : Test I w, wt g *
      (if runs π g A then debt a f r g.1.val else 0)) :=
  (sub_le_sub_left (add_le_add (mul_le_mul_of_nonneg_right (coeff_bound hw A) ha) le_rfl) _).trans
    (charge hw A a f r)

end PolylogExtractors.ChangeCurve.Groups

end

/-! ## The shortfall under a partial Poisson replacement -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Hybrid

variable {X Y I U W : Type} {k n m d r t s j : ℕ} {p : Seed}
open Majorant Labels
variable {a z u : ℝ}

/-- Expected positive shortfall below `a` for a Poisson count of mean `z`. -/
@[expose] def gap (a z : ℝ) :=
  ∑ i ∈ range (⌊a⌋₊+1), pos (a-i) * pois z i

theorem gap_mean (a z : ℝ) : Mean z (fun i => pos (a-i)) (gap a z) := by
  apply hasSum_sum_of_ne_finset_zero
  intro i hi
  have h : a < i := (Nat.lt_floor_add_one a).trans_le (by
    rw [mem_range,not_lt] at hi; exact_mod_cast hi)
  simp [pos,max_eq_right (sub_nonpos.mpr h.le)]

theorem gap_call (ha : a < j+1) (z : ℝ) : gap a z = call j a z - z + a := by
  have e : Mean z (fun i => pos (a-i)) (∑ i ∈ range (j+1), pos (a-i)*pois z i) := by
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    have h : a < i := ha.trans_le (by rw [mem_range,not_lt] at hi; exact_mod_cast hi)
    simp [pos,max_eq_right (sub_nonpos.mpr h.le)]
  rw [HasSum.unique (gap_mean a z) e,call]
  ring

theorem gap_zero (a : ℝ) : gap a 0 = pos a := by
  rw [gap_call (Nat.lt_floor_add_one a),Labels.at_zero,pos,pos]
  simp only [max_def]
  split_ifs <;> linarith

theorem gap_deficit (θ : ℝ) (hz : 0 ≤ z) :
    gap (θ*z) z = deficit θ z :=
  HasSum.unique (gap_mean _ _) (deficit_mean θ hz)

theorem gap_diff (a : ℝ) (hz : 0 ≤ z) :
    |gap (a-1) z - gap a z| ≤ 1 := by
  have i := gap_mean (a-1) z
  have u := gap_mean a z
  have v : gap a z ≤ gap (a-1) z + 1 := by
    apply u.mono (i.add (Mean.const z 1)) hz
    intro j
    dsimp [pos]
    exact max_le (by linarith [le_max_left (a-1-j) (0:ℝ)])
      (by linarith [le_max_right (a-1-j) (0:ℝ)])
  have g : gap (a-1) z ≤ gap a z :=
    i.mono u hz fun _ => max_le_max (by linarith) le_rfl
  rw [abs_le]
  constructor <;> linarith

theorem gap_step (a : ℝ) (t : Prop) [Decidable t] (hz : 0 ≤ z) (hp : 0 ≤ u) :
    (if t then gap (a-1) z else gap a z) ≤
      gap a (z+u) + ((if t then 1 else 0)-u)*(gap (a-1) z-gap a z) := by
  let k := ⌊a⌋₊
  have h : a < k+1 := Nat.lt_floor_add_one a
  have d := Labels.support h hz (add_nonneg hz hp)
  rw [gap_call h,gap_call h,gap_call (show a-1 < k+1 by linarith)]
  unfold delta at d
  split <;> linarith only [d]

end PolylogExtractors.ChangeCurve.Hybrid

end

/-! # Color deficits with a varying set of unresolved positions -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Color

open Hybrid
variable {I : Type} [Fintype I] {E U : Finset I} {i : I} {d : ℕ}

/-- Probability of a particular color under the uniform law on `d` bits. -/
@[expose] def atom (d : ℕ) : ℝ := 1/2^d

theorem atom_pos (d : ℕ) : 0 < atom d := by unfold atom; positivity

theorem avg_color (r : ℝ) (z : Word d) :
    avg (fun c => (if c = z then 1 else 0)*r) = atom d * r := by
  rw [Avg.mulc]
  simp [avg,atom,Word]

/-- Real count of positions in `E` satisfying the report condition `R`. -/
@[expose] def number (E : Finset I) (R : I → Prop) : ℝ :=
  ∑ i ∈ E, hit R i

omit [Fintype I] in
theorem number_mono (R : I → Prop) (b : U ⊆ E) : number U R ≤ number E R :=
  sum_le_sum_of_subset_of_nonneg b fun i _ _ => (hit_bound R i).1

omit [Fintype I] in
theorem number_add [DecidableEq I] (R : I → Prop) (v : i ∉ U) :
    number (insert i U) R = hit R i + number U R :=
  sum_insert v

/-- R marks the positions having the prescribed report. The set U is still genuine. -/
@[expose] def threshold (θ : ℝ) (z : Word d) (U : Finset I) (R : I → Prop)
    (c : I → Word d) :=
  θ*(number univ R * atom d) - number U (fun i => R i ∧ c i = z)

/-- Expected color shortfall keeping colors on `U` and replacing other hits by a Poisson count. -/
@[expose] def stage (θ : ℝ) (z : Word d) (U : Finset I) (R : I → Prop)
    (c : I → Word d) :=
  gap (threshold θ z U R c) ((number univ R-number U R)*atom d)

/-- For `i ∉ U`, change in Poisson shortfall from a color hit at `i`, zero if the report fails. -/
@[expose] def slope (θ : ℝ) (z : Word d) (U : Finset I) (i : I)
    (R : I → Prop) (c : I → Word d) :=
  let a := threshold θ z U R c
  let b := (number univ R-number U R-1)*atom d
  if R i then gap (a-1) b - gap a b else 0

theorem stage_start (θ : ℝ) (z : Word d) (R : I → Prop) (c : I → Word d) :
    stage θ z univ R c = pos (threshold θ z univ R c) := by
  rw [stage,sub_self,zero_mul,gap_zero]

theorem stage_end (θ : ℝ) (z : Word d) (R : I → Prop) (c : I → Word d) :
    stage θ z ∅ R c = deficit θ (number univ R*atom d) := by
  have b : 0 ≤ number univ R * atom d :=
    mul_nonneg (sum_nonneg fun i _ => (hit_bound _ i).1) (atom_pos d).le
  simpa [stage,threshold,number] using gap_deficit θ b

end PolylogExtractors.ChangeCurve.Color

end

/-! ## One honest color and its Poisson increment -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Color

open Hybrid
variable {I : Type} [Fintype I] {E U : Finset I} {i : I} {d : ℕ}

variable [DecidableEq I] {θ : ℝ} {z : Word d}

theorem mean_left (v : i ∉ U) (R : I → Prop) (b : R i) :
    0 ≤ (number univ R-number U R-1)*atom d := by
  have l := number_mono R (subset_univ (insert i U))
  rw [number_add R v,hit,ite_eq_left b] at l
  exact mul_nonneg (by linarith) (atom_pos _).le

theorem slope_bound (v : i ∉ U) (R : I → Prop) (c : I → Word d) :
    |slope θ z U i R c| ≤ 1 := by
  dsimp [slope]
  split
  · next b => exact gap_diff _ (mean_left v R b)
  simp

omit [DecidableEq I] in
theorem slope_congr {c c' : I → Word d} (e : ∀ j ∈ U, c j = c' j)
    (R : I → Prop) : slope θ z U i R c = slope θ z U i R c' := by
  have b : threshold θ z U R c = threshold θ z U R c' := by
    unfold threshold
    congr 1
    exact sum_congr rfl fun j b => by simp [hit,e j b]
  simp only [slope,b]

theorem stage_step (θ : ℝ) (z : Word d) (v : i ∉ U) (R : I → Prop)
    (c : I → Word d) :
    stage θ z (insert i U) R c ≤ stage θ z U R c +
      ((if c i = z then 1 else 0) - atom d) * slope θ z U i R c := by
  by_cases h : R i
  · have b := gap_step (threshold θ z U R c) (c i = z) (mean_left (d:=d) v R h) (atom_pos d).le
    rw [show (number univ R-number U R-1)*atom d + atom d =
      (number univ R-number U R)*atom d by ring] at b
    unfold stage slope threshold
    unfold threshold at b
    rw [number_add R v,number_add _ v]
    by_cases j : c i = z
    · simpa [hit,h,j,sub_add_eq_sub_sub,sub_right_comm _ (1:ℝ)] using b
    · simpa [hit,h,j,sub_add_eq_sub_sub,sub_right_comm _ (1:ℝ)] using b
  simp only [stage,threshold,number_add _ v,slope]
  simp [hit,h]

end PolylogExtractors.ChangeCurve.Color

end

/-! ## One group of simultaneous reports and honest colors -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Color

open Hybrid
variable {X Y I J : Type} {n d : ℕ} {T : Wheel n d}

/-- Original and substituted addresses, an activation event and report tests for one candidate
group. -/
structure Scene (T : Wheel n d) (I J X Y : Type) where
  /-- Left summand of the original address at each candidate position. -/
  addr : I → X → Word n
  /-- Common right summand added to every original left address. -/
  right : Y → Word n
  /-- Left summand at each reported site. -/
  f : J → X → Word n
  /-- Right summand at each reported site. -/
  g : J → Y → Word n
  /-- Event on the input pair where this group is tested. -/
  live : X → Y → Prop
  /-- Rule selecting candidate positions from the full list of reported colors. -/
  matchR : (J → Word d) → I → Prop

namespace Scene
variable (q : Scene T I J X Y)

/-- Colors of the original sums at every candidate position. -/
@[expose] def labels (x : X) (y : Y) (i : I) := T.G (q.addr i x + q.right y)
/-- Positions selected by applying the report rule to the substituted colors. -/
@[expose] def points (x : X) (y : Y) := q.matchR (fun j => T.G (q.f j x + q.g j y))

/-- Entropy and test bounds with distinct originals disjoint from reported sites on live pairs. -/
structure Valid [Fintype I] [Fintype J] (A : Finset X) (B : Finset Y) : Prop where
  left : ∀ i, cap A (q.addr i) T.k
  right : cap B q.right T.k
  room : Fintype.card I + Fintype.card J ≤ T.R
  mask : Screen T.call q.live
  distinct : ∀ x ∈ A, ∀ y ∈ B, q.live x y → Function.Injective (fun i => q.addr i x)
  apart : ∀ x ∈ A, ∀ y ∈ B, q.live x y → ∀ i j, q.f j x + q.g j y ≠ q.addr i x + q.right y

variable [Fintype I] [Fintype J]

/-- Centered hit indicator times the Poisson increment, restricted to live pairs. -/
@[expose] def step (θ : ℝ) (z : Word d) (U : Finset I) (i : I) (x : X) (y : Y) :=
  if q.live x y then
    ((if q.labels x y i = z then 1 else 0)-atom d) * slope θ z U i (q.points x y) (q.labels x y)
  else 0

/-- Color shortfall at stage `U` on live pairs and zero elsewhere. -/
@[expose] def cost (θ : ℝ) (z : Word d) (U : Finset I) (x : X) (y : Y) :=
  if q.live x y then stage θ z U (q.points x y) (q.labels x y) else 0

omit [Fintype J] in
theorem cost_step (θ : ℝ) (z : Word d) {U : Finset I} {i : I} (v : i ∉ U) (x : X) (y : Y) :
    q.cost θ z (insert i U) x y ≤ q.cost θ z U x y + q.step θ z U i x y := by
  by_cases r : q.live x y
  · simpa only [cost,step,ite_eq_left r] using stage_step θ z v (q.points x y) (q.labels x y)
  simp [cost,step,r]

end Scene

end PolylogExtractors.ChangeCurve.Color

end

/-! ## Testing the price of a single honest position -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Color

open Hybrid
variable {X Y I J : Type} {n d : ℕ} {T : Wheel n d}

namespace Scene
variable {q : Scene T I J X Y} {A : Finset X} {B : Finset Y}
variable [Fintype I] [Fintype J] [Nonempty X] [Nonempty Y]

theorem Valid.step_bound (h : q.Valid A B) (θ : ℝ) (z : Word d)
    {i : I} {U : Finset I} (v : i ∉ U) :
    |box A B (q.step θ z U i)| ≤ A.card*B.card*(2*T.ε) := by
  let L := {a : I // a ≠ i}
  let f : L ⊕ J → X → Word n := Sum.elim (fun a => q.addr a.val) q.f
  let g : L ⊕ J → Y → Word n := Sum.elim (fun _ => q.right) q.g
  let c (r : L ⊕ J → Word d) (j : I) := if b : j ≠ i then r (.inl ⟨j,b⟩) else 0
  let R (r : L ⊕ J → Word d) := q.matchR (fun j => r (.inr j))
  let u (r : L ⊕ J → Word d) := slope θ z U i (R r) (c r)
  let test (_ : Y) (r : L ⊕ J → Word d) (a : Word d) :=
    (if a = z then 1 else 0)*u r
  have bound (y : Y) (r : L ⊕ J → Word d) : Weight (test y r) := by
    intro a
    unfold test
    split
    · rw [one_mul]
      exact slope_bound v _ _
    simp
  have small : Fintype.card (L ⊕ J) ≤ T.R := by
    rw [Fintype.card_sum]
    exact (Nat.add_le_add_right (Fintype.card_le_of_injective
      (fun a : L => a.val) Subtype.val_injective) _).trans h.room
  apply Hybrid.compare (p:=T.call) (h.left i) h.right T.correct small f g q.live h.mask test bound
  intro x hx y hy
  by_cases a : q.live x y
  · have e : ∀ k, f k x + g k y ≠ q.addr i x + q.right y := by
      rintro (j|j)
      · exact fun he => j.property (h.distinct x hx y hy a (add_right_cancel he))
      exact h.apart x hx y hy a i j
    simp only [step,a,true_and,ite_true]
    erw [ite_eq_left e]
    let r := fun k => T.G (f k x + g k y)
    have eq : u r = slope θ z U i (q.points x y) (q.labels x y) := by
      apply slope_congr
      intro j hj
      have neq : j ≠ i := fun l => v (l ▸ hj)
      simp only [c,dite_eq_left neq]
      rfl
    change _ = (if q.labels x y i = z then 1 else 0)*u r - avg
      (fun a => (if a = z then 1 else 0)*u r)
    rw [avg_color,eq,sub_mul]
  simp [step,a]

end Scene

end PolylogExtractors.ChangeCurve.Color

end

/-! ## The Poisson bound for simultaneous honest colors -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Color

open Hybrid
variable {X Y I J : Type} {n d : ℕ} {T : Wheel n d}

namespace Scene
variable {q : Scene T I J X Y} {A : Finset X} {B : Finset Y}
variable [Fintype I] [Fintype J] [Nonempty X] [Nonempty Y]

theorem Valid.partialCost (h : q.Valid A B) (θ : ℝ) (z : Word d) (U : Finset I) :
    box A B (q.cost θ z U) ≤ box A B (q.cost θ z ∅) +
      U.card*(A.card*B.card*(2*T.ε)) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U v ih =>
    have p := le_trans (le_abs_self _) (h.step_bound θ z v)
    have r : box A B (q.cost θ z (insert i U)) ≤
        box A B (q.cost θ z U) + box A B (q.step θ z U i) := by
      simp only [box,← sum_add_distrib]
      exact sum_le_sum fun x _ => sum_le_sum fun y _ => q.cost_step θ z v x y
    rw [card_insert_of_notMem v,Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc]
    exact r.trans (add_le_add ih p)

/-- A matching report contributes the scaled uniform probability minus its actual color
indicator. -/
@[expose] def point (θ : ℝ) (z : Word d) (P : Prop) (a : Word d) :=
  θ * ((if P then 1 else 0) * atom d) - (if P ∧ a = z then 1 else 0)

omit [Fintype J] [Nonempty X] [Nonempty Y] in
theorem sum_point (θ : ℝ) (z : Word d) (R : I → Prop) (c : I → Word d) :
    (∑ i, point θ z (R i) (c i)) = threshold θ z univ R c := by
  simp only [point,threshold,number,hit,sum_sub_distrib,sum_mul,mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases h : R i ∧ c i = z <;> simp [h]

theorem Valid.poisson (h : q.Valid A B) (θ : ℝ) (z : Word d) :
    box A B (fun x y => if q.live x y then pos (∑ i,
        point θ z (q.points x y i) (q.labels x y i)) else 0) ≤
    box A B (fun x y => if q.live x y then
      deficit θ (number univ (q.points x y)*atom d) else 0)
    + Fintype.card I * (A.card*B.card*(2*T.ε)) := by
  simpa only [box,cost,stage_start,stage_end,card_univ,sum_point] using h.partialCost θ z univ

end Scene

end PolylogExtractors.ChangeCurve.Color

end

/-! ## Tests of a supporting line for the Poisson deficit -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Color

open Hybrid
variable {X Y I J : Type} {n d : ℕ} {T : Wheel n d}

namespace Scene
variable {q : Scene T I J X Y} {A : Finset X} {B : Finset Y}
variable [Fintype I] [Fintype J] [Nonempty X] [Nonempty Y]

theorem Valid.debt (h : q.Valid A B) (θ a b : ℝ) (z : Word d)
    (support : ∀ r, 0 ≤ r → deficit θ r ≤ a + b*r) :
    box A B (fun x y => if q.live x y then Groups.debt a
      (fun i => point θ z (q.points x y i) (q.labels x y i))
      (fun i => b*(hit (q.points x y) i * atom d)) univ else 0) ≤
    Fintype.card I * (A.card*B.card*(2*T.ε)) := by
  have l := h.poisson θ z
  have e (x : X) (y : Y) : deficit θ (number univ (q.points x y) * atom d) ≤
      a + ∑ i, b*(hit (q.points x y) i * atom d) := by
    rw [← mul_sum,← sum_mul]
    exact support _ (mul_nonneg (sum_nonneg fun i _ => (hit_bound _ i).1) (atom_pos _).le)
  refine le_trans ?_ (sub_le_iff_le_add'.mpr l)
  unfold box
  rw [← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun y _ => ?_
  by_cases u : q.live x y
  · simp only [Groups.debt,ite_eq_left u]
    exact sub_le_sub_left (e x y) _
  simp [u]

end Scene

end PolylogExtractors.ChangeCurve.Color

end

/-! ## Pointwise prediction of a prescribed nonfallback index -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Predict

open WalshRank hiding Word
variable {n h k v d : ℕ} {P : Word n → Word n → Prop}

open Mosaic Mosaic.Joint

variable {a p : ℕ}

theorem packed_predict (E : Word n → Finset (Cuts.State a))
    (hp : 1 ≤ a) (w : Word (p*a)) (hw : w ≠ 0)
    (h : ∀ i, Cheap (fun x y => i ∈ E (x+y)) v) :
    Cheap (fun x y => packRows p (E (x+y)) = w) (listCost a v) := by
  by_cases hit : ∃ B : Finset (Cuts.State a), packRows p B = w
  · obtain ⟨B,rfl⟩ := hit
    have b : p ≤ B.card := by
      by_contra g
      exact hw (dite_eq_right g)
    have eq (z : Word n) :
        packRows p (E z) = packRows p B ↔ firstRows p (E z) = firstRows p B := by
      constructor
      · intro f
        have u : p ≤ (E z).card := by
          by_contra g
          exact hw (f.symm.trans (dite_eq_right g))
        rw [firstRows,firstRows,dite_eq_left u,dite_eq_left b,packRows_common u b f]
      · intro f
        rw [← pack_first p (E z),f,pack_first]
    simp only [eq]
    exact first_predict E hp _ (by rw [first_card]; exact min_le_left _ _) h
  have e (B : Finset (Cuts.State a)) : packRows p B ≠ w := fun b => hit ⟨B,b⟩
  simpa [e] using fixed_predicate (n := n) False (listCost a v)

theorem packed_rank {s : ℕ} (z : p*a = s)
    (E : Word n → Finset (Cuts.State a))
    (hp : 1 ≤ a) (w : Word s) (hw : w ≠ 0)
    (h : ∀ i, Cheap (fun x y => i ∈ E (x+y)) v) :
    Cheap (fun x y => Strip.relabel z (packRows p (E (x+y))) = w) (listCost a v) := by
  subst s
  exact packed_predict E hp w hw h

end PolylogExtractors.ChangeCurve.Predict

end
