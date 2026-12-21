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

abbrev Piece (I : Type) (w : ℕ) := {e : Finset I // e.card ≤ w}
abbrev Test (I : Type) (w : ℕ) := Piece I w × Option I

@[expose] def chosen (w : ℕ) (π : Equiv.Perm I) (A : Finset I) : Piece I w :=
  ⟨sample w π A, by rw [sample_card]; exact min_le_left _ _⟩

@[expose] def runs (π : Equiv.Perm I) (g : Test I w) (A : Finset I) : Prop :=
  chosen w π A = g.1 ∧ ∀ i, g.2 = some i → i ∈ A ∧ i ∉ g.1.val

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
