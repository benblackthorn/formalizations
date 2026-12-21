module

public import PEExpandedAmbient

public section
noncomputable section

/-! # Signed comparison on a graph with a designated representative -/

section

namespace PolylogExtractors.Expanded.Experiment
open Classical Finset PolylogExtractors.Dense Dense.Binary Tables

variable {q : Experiment} {R G D m k t : ℕ} {c : Word q.ky → Word t}
  {ι A : Type} [Fintype ι] [Nonempty A] (a : q.Label) (s : q.Ω) (P : ι → ι → Prop)
  (u : ι) (z : ∀ j, P u j) (l : Fintype.card ι ≤ 2)
  (F : Word q.ky → (Others u → Word q.p.e) → ℝ) (v : ∀ y, Weight (F y))

include z l v in
theorem Access.edge (h : Access q R G D m k c)
    (x : Word q.p.n → ι → Word q.p.k) (μ : Word q.p.n → ℝ) (hx : Source μ (q.p.m/4))
    (xv : ∀ w, μ w ≠ 0 → Function.Injective (x w) ∧ q.X (x w u) = w)
    (i : Word t) (η : Word q.ky → ℝ) (hy : Source η k) (hi : ∀ y, η y ≠ 0 → c y = i) :
    |∑ w, ∑ y, μ w * η y * q.tap a s P u F (x w) y| ≤
      2^(q.guards a P).card*(1/(2:ℝ)^q.p.a₀) := by
  let f (j : q.Raw a u) (w : Word q.p.n) := q.recordL a u (x w) j
  let B (j : ι) (w : Word q.p.n) (y : Word q.ky) := q.A (x w j) y = a.1
  have levels (j : ι) : Level (B j) {y | c y = i} q.p.ρ :=
    (h.levels i a.1).pull (fun w => x w j) id (fun _ g => g)
  have e := h.bias (u:=id) Function.injective_id hx hy hi levels f (rivalFn a u)
    (rivals a u) (q.raw_size a u l) l
  have d := Dense.Seed.compare e (by positivity) (q.answer_le a s u F v)
  have r := (d.eq (fun w => q.markL a (x w)) (q.markR a)).avoid (q.guards a P)
    (fun j w => q.guardL a (x w) j) (fun j y => q.guardR a y j)
  refine le_trans (le_of_eq ?_)
    (r.plain.trans (mul_le_mul_of_nonneg_left (History.Schedule.scaled_fee (le_refl _)) (by positivity)))
  congr 1
  refine sum_congr rfl fun w _ => sum_congr rfl fun y _ => ?_
  by_cases mw : μ w = 0
  · simp [mw]
  obtain ⟨j,hj⟩ := xv w mw
  rw [weights a s P u z F h.toBasic (x w) j y,hj]
  congr 7

end PolylogExtractors.Expanded.Experiment

end

/-! ## Reconstructing a signed test with the first input retained -/

section

namespace PolylogExtractors.Expanded.Experiment
open Classical Finset PolylogExtractors.Dense Dense.Binary Tables

variable {q : Experiment} {R G D m k t : ℕ} {c : Word q.ky → Word t}
  (U : q.Mask) (i : Word q.p.obs) (T : Word q.p.k → q.Label → q.Ω → ℝ)
  (b : ∀ x a, Weight (T x a))

@[expose] def marked (x : Word q.p.k) (y : Word q.ky) :=
  if q.A x y = i then if q.changedAt x y = U then q.contrast T x y else 0 else 0

@[expose] def masked_test (x : Word q.p.k) (z : ↥U → Word q.p.e) (w : Word q.p.e) :=
  T x (q.recover U i (q.X x) z) (q.pull w)

theorem view_value (x : Word q.p.k) (y : Word q.ky) (u v : ℝ) :
    u*v*marked U i T x y =
    if q.rightMark U (q.X x) = q.leftMark U (q.Y y) then
      (if ∀ _ : Unit, q.A x y = i then
        if ∀ j : ↥U, q.rival j.val x y ≠ q.main x y then v*u else 0 else 0) *
      let test := masked_test U i T x (fun j => q.G (q.rival j.val x y))
      test (q.G (q.main x y)) - avg test
    else 0 := by
  by_cases h : q.A x y = i
  · subst i
    rw [ite_eq_left (show ∀ _ : Unit, q.A x y = q.A x y from fun _ => rfl)]
    by_cases g : q.changedAt x y = U
    · obtain ⟨a,d⟩ := (q.match_mark U x y).mp g
      unfold masked_test
      simp only [marked,g,ite_true,q.recover_eq g,contrast,seedAt,a.symm,
        ite_eq_left d,mul_comm u v]
    simp only [marked,ite_true,ite_eq_right g,mul_zero]
    split
    · next e =>
      have w := mt (q.match_mark U x y).mpr g
      have f := fun j => w ⟨e.symm,j⟩
      rw [ite_eq_right f,zero_mul]
    rfl
  simp [marked,h]

include b in
theorem mark_bound (x : Word q.p.k) (y : Word q.ky) : |marked U i T x y| ≤ 2 := by
  unfold marked
  split_ifs
  · refine (abs_sub _ _).trans ?_
    have e := (Avg.abs_le _).trans (Avg.le fun z => b x (q.label x y) (q.pull z))
    exact (add_le_add (b x _ _) e).trans (by norm_num)
  all_goals norm_num

end PolylogExtractors.Expanded.Experiment

end

/-! ## The first signed comparison on a dense support -/

section

namespace PolylogExtractors.Expanded.Experiment
open Classical Finset PolylogExtractors.Dense Dense.Binary Tables

variable {q : Experiment} {R G D m k t : ℕ} {c : Word q.ky → Word t}
  (U : q.Mask) (i : Word q.p.obs) (T : Word q.p.k → q.Label → q.Ω → ℝ)
  (b : ∀ x a, Weight (T x a))

include b in
theorem Access.mask (h : Access q R G D m k c) :
    |avg (fun y => avg fun x => marked U i T x y)| ≤ 2*(1/2^q.p.a₀) := by
  rw [← one_mul (2*(1/(2:ℝ)^q.p.a₀))]
  refine blend c _ h.ample (fun y => (Avg.abs_le _).trans (Avg.le fun x =>
    mark_bound _ _ _ b _ _)) le_rfl ?_
  intro a η hy he
  have j : Fintype.card ↥U ≤ q.p.need.R := by
    have r := Fintype.card_subtype_le (fun i => i ∈ U)
    rw [Fintype.card_fin] at r
    exact r.trans (show q.p.t ≤ 2*q.p.t+1 by omega)
  have bound : q.p.m / 4 ≤ q.p.k := by have := h.scale.valid_m; omega
  have H := h.bias (P:=fun _ : Unit => fun x y => q.A x y = i)
    h.injX (Dense.full bound) hy he (fun _ => h.levels a i)
    (fun j : ↥U => fun x => q.f j.val (q.X x)) (fun j => q.g j.val)
    (fun j => Or.inr ⟨j.val,rfl⟩) j (by simp)
  have K := Dense.Seed.left H (by positivity) (T:=masked_test U i T) (fun _ _ _ => b _ _ _)
  have L := (K.eq (q.rightMark U ∘ q.X) (q.leftMark U ∘ q.Y)).plain
  rw [one_mul]
  refine le_trans (le_of_eq ?_) (L.trans (History.Schedule.scaled_fee (le_refl _)))
  congr 1
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← flat_avg,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_assoc]
  rw [view_value U i T x y]
  simp only [Function.comp_apply,main,rival]
  congr 6

end PolylogExtractors.Expanded.Experiment

end

/-! ## The two comparison hypotheses furnished by the reciprocal sum -/

section

namespace PolylogExtractors.Expanded.Experiment
open Classical Finset PolylogExtractors.Dense Dense.Binary Tables

variable {q : Experiment} {R G D m k t : ℕ} {c : Word q.ky → Word t}
  {ι A : Type} [Fintype ι] [Nonempty A] (a : q.Label) (s : q.Ω) (P : ι → ι → Prop)
  (u : ι) (z : ∀ j, P u j) (l : Fintype.card ι ≤ 2)
  (F : Word q.ky → (Others u → Word q.p.e) → ℝ) (v : ∀ y, Weight (F y))

include z l v in
theorem Access.graph (h : Access q R G D m k c)
    (S : Finset A) (x : A → ι → Word q.p.k) (ix : ∀ r ∈ S, Function.Injective (x r))
    {B : ℝ} (b0 : 0 ≤ B)
    (b : ∀ r, ((S.filter (fun w => q.X (x w u) = r)).card:ℝ) ≤ B) :
    |∑ w ∈ S, avg (q.tap a s P u F (x w))| ≤ 2^(q.p.m/4)*B + S.card*q.fee := by
  refine Tables.bound (k:=q.p.m/4) S (fun w => q.X (x w u)) b0 q.fee_nn
    (fun w => avg (q.tap a s P u F (x w))) b
    (fun w _ => (Avg.abs_le _).trans (Avg.le (q.tap_le _ _ _ _ _ v _))) ?_
  intro μ hx σ hs
  let g (w : Word q.p.n) := q.tap a s P u F (x (σ w))
  have xv (w) (e : μ w ≠ 0) := And.intro (ix _ (hs w e).1) (hs w e).2
  let H (y) := ∑ w, μ w * g w y
  have w (y) : |H y| ≤ 2 := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum (g:=μ) ?_) ?_)
    · intro r _
      rw [abs_mul,abs_of_nonneg (hx.1 r)]
      exact mul_le_of_le_one_right (hx.1 r) (q.tap_le _ _ _ _ _ v _ _)
    rw [hx.2.1]
    norm_num
  have e : (∑ r, μ r * avg (q.tap a s P u F (x (σ r)))) = avg H := by
    unfold H g
    rw [Avg.sum]
    simp only [Avg.cmul]
  rw [e,fee]
  refine blend c _ h.ample w (one_le_pow₀ (by norm_num)) ?_
  intro i η hy hi
  have r := h.edge a s P u z l F v (fun w => x (σ w)) μ hx xv i η hy hi
  refine le_trans (le_of_eq ?_)
    (r.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (q.guard_size a P l)) (by positivity)))
  congr 1
  conv_rhs => rw [sum_comm]
  simp only [H,g,mul_sum,mul_assoc,mul_left_comm (η _) (μ _)]

theorem Access.good (h : Access q R G D m k c) : q.Good :=
  ⟨h.toBasic,fun U i T b => h.mask U i T b,
    fun a s P u z l F v S x ix => h.graph a s P u z l F v S x ix⟩

end PolylogExtractors.Expanded.Experiment

end
