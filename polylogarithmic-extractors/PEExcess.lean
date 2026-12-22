module

public import PEJointChangesGuarantees

public section
noncomputable section

/-! # Uniform arithmetic for the seed, the read and the output widths -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges

open JointCells

/-- Uniform computations and polynomial bounds for the plan's dimensions, thresholds and seed
multiplier. -/
structure Port {I : Type} (r : I → ℕ) (o : I → ℕ → ℕ) (p : I → Plan) : Prop where
  dim : Small r o (fun i => (p i).v.n)
  ambient : Small r o (fun i => (p i).n)
  entropy : Small r o (fun i => (p i).k)
  error : Small r o (fun i => (p i).b)
  changes : Small r o (fun i => (p i).t)
  obs : Small r o (fun i => (p i).obs)
  rank : Small r o (fun i => (p i).ρ)
  constant : Small r o (fun i => (p i).C₁)

namespace Port

variable {I : Type} {r : I → ℕ} {o : I → ℕ → ℕ} {p : I → Plan}

theorem ix (h : Port r o p) (s : I → ℕ) :
    Port (fun z : Steps s => r z.1) (Program.indexed o s) (fun z => p z.1) :=
  ⟨h.dim.ix s,h.ambient.ix s,h.entropy.ix s,h.error.ix s,
    h.changes.ix s,h.obs.ix s,h.rank.ix s,h.constant.ix s⟩

theorem width (h : Port r o p) : Small r o (fun i => (p i).m) :=
  (((h.entropy.sub h.obs).add (.const 2)).sub ((Small.const 2).mul h.error)).div
    (h.changes.add (.const 1))

theorem cost (h : Port r o p) : Small r o (fun i => (p i).B) :=
  (h.ambient.scale.add h.error).add h.obs

theorem density (h : Port r o p) : Small r o (fun i => (p i).J) :=
  let n := ((h.width.add h.cost).sub (.const 1)).div h.cost
  (Small.const 1).add (((Small.const 2).add n).clog (by decide : 1 < 2))

theorem names (h : Port r o p) : Small r o (fun i => (p i).d) :=
  (h.constant.mul h.cost).mul h.density

theorem precision (h : Port r o p) : Small r o (fun i => (p i).u) :=
  (Small.const _).mul h.cost

theorem tail (h : Port r o p) (a : Bool) :
    Small r o (fun i => (p i).m+a.toNat-(p i).d) :=
  (h.width.add (.const _)).sub h.names

end Port

end PolylogExtractors.JointChanges

end

/-! ## Invoking the joint seed and the uncorrected read -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Port

open JointCells
variable {I : Type} {r : I → ℕ} {o : I → ℕ → ℕ} {p : I → Plan}
  {A : ℕ} {kit : Kit A}

theorem seed (h : Port r o p) (f : ∀ i, Fits kit (p i)) (a : Bool)
    {x : ∀ i, Word (p i).n} (j : Program r o (fun i => number (x i))) :
    Program r o (fun i => number (((f i).make a).G (x i))) := by
  have d := h.names.add h.names
  exact kit.call (fun i => (f i).request) h.ambient (h.width.div (.const 4))
    (((Small.const 16).mul (h.changes.add (.const 1))).mul d) d
    (((Small.const 2).mul h.changes).add (.const 1)) h.rank (z := x) j

theorem first_read (h : Port r o p) (f : ∀ i, Fits kit (p i)) (a : Bool)
    {z : ∀ i, Word (p i).d} {x : ∀ i, Word (p i).n}
    (s : Program r o (fun i => number (z i))) (j : Program r o (fun i => number (x i))) :
    Program r o (fun i => number ((f i).prefixHash a (z i) (x i))) := by
  have b := kit.late.call (i := fun i => (f i).long) h.ambient
    (h.width.sub ((Small.const 3).mul h.precision)) (h.precision.add (.const 3))
    (z := z) (u := x) s j
  exact b.extract (h.tail a) (.const 0)

end PolylogExtractors.JointChanges.Port

end

/-! ## Shortening the answer and the observed list -/

section

open Classical

namespace PolylogExtractors

open Finset

theorem TV.process {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    {m : ℕ} (p : X → ℝ) (q : Y → ℝ) (w : X → Y → ℝ) (k : X → Y → A)
    (F : X → Y → Word m) (f : A → B) :
    distance p q w (fun x y => f (k x y)) F ≤ distance p q w k F := by
  obtain ⟨T,b,g⟩ := TV.optimal p q w (fun x y => f (k x y)) F
  rw [← g]
  exact TV.bounded (T := fun a z => T (f a) z) (fun _ _ => b _ _)

namespace ListCase

variable {v : ListCase} {n l m t : ℕ} {mode : Mode}

/-- Some fixed second input makes the output range over the entire alphabet. -/
@[expose] def fullColumn (mode : Mode) (F : Word n × Word n → Word m) :=
  ∃ y, Function.Surjective (fun x => F (read mode x y))

theorem reports_map (mode : Mode) (F : Word n × Word n → Word m)
    (f g : Changes n t) (e : Word m → Word l) (x y : Word n) :
    reports mode f g (e ∘ F) x y = fun i => (reports mode f g F x y i).map e := by
  funext i
  unfold reports
  split <;> rfl

theorem shorter {u : ℕ} (mode : Mode) (F : Word n × Word n → Word m)
    (f g : Changes n t) (e : Word m → Word l)
    (a : ∀ T : Word l → ℝ, avg (fun z => T (e z)) = avg T)
    (p q : Word n → ℝ) (P : Word n → Word n → Word n) (A : Word n → Word n → Word u) :
    distance p q (fun _ _ => 1) (fun x y => (P x y,A x y,reports mode f g (e ∘ F) x y))
        (fun x y => e (F (read mode x y))) ≤
      distance p q (fun _ _ => 1) (fun x y => (P x y,A x y,reports mode f g F x y))
        (fun x y => F (read mode x y)) := by
  let M := fun r : Word n × Word u × (Fin t → Option (Word m)) =>
    (r.1,r.2.1,fun i => (r.2.2 i).map e)
  simp only [reports_map]
  exact (TV.process _ _ _ (fun x y => (P x y,A x y,reports mode f g F x y)) _ M).trans
    (Urn.shrink _ _ _ _ _ e a)

end ListCase
end PolylogExtractors

end

/-! ## A recurrence for binomial coefficients -/

section

open Classical

namespace PolylogExtractors

namespace Sampling

open Real Finset Poisson

variable {N R s i j : ℕ}

/-- The real-valued binomial recurrence. The right side vanishes above support. -/
theorem choose_rec (n k : ℕ) :
    (k+1:ℝ) * n.choose (k+1) = (n-(k:ℝ)) * n.choose k := by
  rcases le_or_gt k n with h | h
  · have hu := congrArg (fun x : ℕ => (x:ℝ)) (Nat.choose_succ_right_eq n k)
    simp only [Nat.cast_mul, Nat.cast_succ, Nat.cast_sub h] at hu
    rw [mul_comm, hu, mul_comm]
  simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (show n < k+1 by omega)]

end Sampling
end PolylogExtractors

end

/-! ## Bounding the Poisson mass of an initial interval -/

section

open Classical

namespace PolylogExtractors

namespace Sampling

open Real Finset Poisson

variable {N R s i j : ℕ}

/-- The Poisson mass on a finite initial interval is at most one. -/
theorem sum_pois {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (∑ i ∈ range k, pois x i) ≤ 1 := by
  simp only [pois, mul_div_assoc, ← mul_sum, exp_neg]
  exact (inv_mul_le_iff₀ (exp_pos x)).2 (by simpa using sum_le_exp_of_nonneg hx k)

end Sampling
end PolylogExtractors

end

/-! ## The Poisson excess as an envelope of finite tails -/

section

open Classical

namespace PolylogExtractors

namespace Tail

open Real Finset Poisson

variable {a x y : ℝ} {j : ℕ}

/-- Cumulative Poisson mass through j. -/
@[expose] def cdf (j : ℕ) (x : ℝ) := ∑ i ∈ range (j+1), pois x i

/-- The affine excess obtained by using the upper tail past a fixed index. -/
@[expose] def test (j : ℕ) (a x : ℝ) := (1-a) * (1 - cdf j x) + pois x j

/-- Cumulative mass never exceeds one on the positive half-line. -/
theorem cdf_le (hx : 0 ≤ x) (j : ℕ) : cdf j x ≤ 1 := Sampling.sum_pois hx _

/-- The exact finite sum for a given threshold test. -/
theorem finite_test (hx : 0 < x) (a : ℝ) (j : ℕ) :
    1-a + (∑ i ∈ range (j+1), (a - i/x) * pois x i) = test j a x := by
  induction j with
  | zero =>
    simp [test, cdf]
    ring
  | succ j ih =>
    rw [sum_range_succ, ← add_assoc, ih]
    have hr : ((j:ℝ)+1) / x * pois x (j+1) = pois x j := by
      rw [div_mul_eq_mul_div, mass_rec, mul_div_cancel_left₀ _ hx.ne']
    simp only [test, cdf, sum_range_succ, Nat.cast_succ]
    linarith

/-- Each fixed threshold is a lower bound on the full excess. -/
theorem test_le (hx : 0 < x) (j : ℕ) (a : ℝ) : test j a x ≤ excess a x := by
  rw [← finite_test hx, excess]
  apply add_le_add_right
  let s := range (j+1)
  let t := range (⌊a*x⌋₊+1)
  calc
    _ ≤ ∑ i ∈ s, pos (a-i/x) * pois x i :=
      sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (le_max_left _ _) (mass_nonneg hx.le _))
    _ ≤ ∑ i ∈ s ∪ t, pos (a-i/x) * pois x i :=
      sum_le_sum_of_subset_of_nonneg subset_union_left
        (fun i _ _ => mul_nonneg (le_max_right _ _) (mass_nonneg hx.le _))
    _ = _ := by
      symm
      apply sum_subset (s₂ := s ∪ t) subset_union_right
      intro i _ hi
      have h : a*x < i := lt_of_not_ge (fun hi' => hi (mem_range.mpr
        (Nat.lt_succ_of_le (Nat.le_floor hi'))))
      simp [pos, max_eq_right (sub_nonpos.mpr ((lt_div_iff₀ hx).mpr h).le)]

/-- Even the right-hand endpoint is represented by the left test.
    The extra summand at an integer threshold is zero. -/
theorem interval (ha : 0 ≤ a) (hx : 0 ≤ x) (hl : (j:ℝ) ≤ a*x) (hr : a*x ≤ j+1) :
    excess a x = test j a x := by
  rcases hx.eq_or_lt with h0 | hp
  · subst x
    have hj : j = 0 := by simpa using hl
    subst j
    simp [excess, test, cdf, pos, pois, max_eq_left ha]
  have hf := Nat.le_floor hl
  rw [← finite_test hp, excess]
  congr 1
  have hsmall :
      (∑ i ∈ range (j+1), (a - i/x) * pois x i) =
      (∑ i ∈ range (j+1), pos (a - i/x) * pois x i) := by
    apply sum_congr rfl
    intro i hi
    have hix : (i:ℝ) / x ≤ a := (div_le_iff₀ hp).2
      ((Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))).trans hl)
    rw [pos, max_eq_left (sub_nonneg.mpr hix)]
  rw [hsmall]
  symm
  apply sum_subset (range_mono (Nat.succ_le_succ hf))
  intro i _ hi
  have hi' : j+1 ≤ i := not_lt.mp (mt mem_range.mpr hi)
  have hi'' : (j:ℝ)+1 ≤ i := by exact_mod_cast hi'
  simp [pos, max_eq_right (sub_nonpos.mpr ((le_div_iff₀ hp).mpr (hr.trans hi'')))]

/-- The optimal test is obtained by flooring the product. -/
theorem at_product (hx : 0 < x) (ha : 0 ≤ a) :
    excess a x = test ⌊a*x⌋₊ a x :=
  interval ha hx.le (Nat.floor_le (mul_nonneg ha hx.le)) (Nat.lt_floor_add_one _).le

/-- Monotonicity in the reported fraction. -/
theorem first_anti (hx : 0 < x) {b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) :
    excess b x ≤ excess a x := by
  rw [at_product hx (ha.trans h)]
  refine le_trans ?_ (test_le hx ⌊b*x⌋₊ a)
  exact add_le_add_left (mul_le_mul_of_nonneg_right (sub_le_sub_left h _)
    (sub_nonneg.mpr (cdf_le hx.le _))) _

/-- Poisson mass one index before j, with value zero to the left of zero. -/
@[expose] def prev (j : ℕ) (x : ℝ) :=
  match j with
  | 0 => 0
  | n+1 => pois x n

/-- A difference of two consecutive masses differentiates the upper one. -/
theorem mass_deriv (j : ℕ) (x : ℝ) :
    HasDerivAt (fun z => pois z j) (prev j x - pois x j) x := by
  cases j with
  | zero =>
    simpa [prev, pois] using (hasDerivAt_id' x).neg.exp
  | succ j =>
    have he : (fun z => pois z (j+1)) = (fun z => pieceFn j z / (j+1 : ℝ)) := by
      funext z
      rw [pieceFn, ← mass_rec, mul_div_cancel_left₀ _ (by positivity)]
    have hp : prev (j+1) x - pois x (j+1) = slope j x / (j+1:ℝ) := by
      rw [prev, eq_div_iff (by positivity), Poisson.slope]
      linarith [mass_rec x j]
    rw [he, hp]
    exact (deriv_piece j x).div_const _

private theorem cdf_deriv (j : ℕ) (x : ℝ) : HasDerivAt (cdf j) (-pois x j) x := by
  induction j with
  | zero =>
    rw [show cdf 0 = fun t => pois t 0 by funext t; simp [cdf]]
    simpa [prev] using mass_deriv 0 x
  | succ j ih =>
    have he : cdf (j+1) = (fun z => cdf j z + pois z (j+1)) := by
      funext z
      rw [cdf, sum_range_succ, cdf]
    rw [he]
    convert ih.fun_add (mass_deriv (j+1) x) using 1
    rw [prev]
    ring

private theorem test_deriv (j : ℕ) (a x : ℝ) :
    HasDerivAt (test j a) (prev j x - a * pois x j) x := by
  change HasDerivAt (fun z => (1-a)*(1-cdf j z) + pois z j) _ _
  convert (((cdf_deriv j x).const_sub 1).const_mul (1-a)).fun_add (mass_deriv j x) using 1
  ring

private theorem dec (a : ℝ) (j : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => -test j a (s/a))
      (-((prev j (t/a) - a * pois (t/a) j) * (1 / a))) t := by
  have he := ((test_deriv j a (t/a)).comp
    (h := fun x => x/a) t ((hasDerivAt_id' t).div_const a)).neg
  exact he

/-- The normalized excess strictly decreases with the mean at any
    positive threshold. Scaling the variable puts all changes at integers. -/
theorem second_anti (ha : 0 < a) (hx : 0 < x) (hy : x ≤ y) :
    excess a y ≤ excess a x := by
  rcases hy.eq_or_lt with rfl | h
  · exact le_rfl
  have hu : -excess a (a*x/a) < -excess a (a*y/a) := by
    refine glue (f := fun t => -excess a (t/a))
      (fun j => increasing (g := fun t => -test j a (t/a)) ?_
        (fun t => (dec a j t).differentiableAt) ?_) (mul_pos ha hx).le
          (mul_lt_mul_of_pos_left h ha)
    · intro z hz
      have hn := (Nat.cast_nonneg _).trans hz.1
      rw [interval (j := j) ha.le (div_nonneg hn ha.le)
        (by rw [mul_div_cancel₀ _ ha.ne']; exact hz.1)
        (by rw [mul_div_cancel₀ _ ha.ne']; exact hz.2)]
    intro t hl _
    rw [(dec a j t).deriv]
    have ht := (Nat.cast_nonneg _).trans_lt hl
    have hp := div_pos ht ha
    have hrec : t/a * prev j (t/a) = j * pois (t/a) j := by
      cases j with
      | zero => simp [prev]
      | succ j => rw [prev, Nat.cast_succ, mass_rec]
    have he : prev j (t/a) < a * pois (t/a) j := by
      apply lt_of_mul_lt_mul_left _ hp.le
      rw [hrec, ← mul_assoc, div_mul_cancel₀ _ ha.ne']
      exact mul_lt_mul_of_pos_right hl (mass_pos hp _)
    exact neg_pos.mpr (mul_neg_of_neg_of_pos (sub_neg.mpr he) (by positivity))
  simpa [mul_div_cancel_left₀ _ ha.ne'] using hu.le

end Tail
end PolylogExtractors

end
