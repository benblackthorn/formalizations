module

public import PEJointCellsPrice

public section
noncomputable section

/-! # Replacement of all seed equations in a falling factorial moment -/

section

open Classical Finset
namespace PolylogExtractors.JointCells.Frame
open Ordered

variable {p : CellCase} {m : Mode} {q : Frame p m} {j : ℕ}
  {A : Obs p} {w : p.Row m → ℝ}

theorem Ready.increment (h : q.Ready) (o : Observed A p.ρ) (hw : Weight w)
    (k : Fin (j+1)) (v : j+1 ≤ p.H) :
    |avg (q.stage A w (j+1) (k.val+1)) - avg (q.stage A w (j+1) k.val)| ≤ ε p ^ 2 := by
  rw [stage_group _ _ _ _ h.small]
  refine address_sum (q:=q) h.kH h.big h.strength v
    (fun s i t b => avg (q.ticket A w s i k t b)) ?_
  intro s i t b
  exact h.ticket (Nat.le_of_succ_le v) s k i o _ _ _ _ (q.loadX_ok s t b)
    (q.loadY_ok s t b hw i)

@[expose] def reduced (q : Frame p m) (A : Obs p) (j : ℕ) (z : p.Trial m) : ℝ :=
  ((q.deck A z).card.descFactorial j:ℝ) / ((2:ℝ)^q.key.d)^j

/-- Telescope the trial averages, for both ordinary and shifted seed weights. -/
theorem hybrid_bound {X : Type} [Fintype X] {g : X → ℝ} {e : ℝ} (f : ℕ → X → ℝ)
    (ends : ∀ z, g z = f j z - f 0 z)
    (step : ∀ t, t < j → |avg (f (t+1)) - avg (f t)| ≤ e) :
    |avg g| ≤ (j:ℝ) * e := by
  rw [funext ends,Avg.sub,← sum_range_sub (fun t => avg (f t)) j]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (sum_le_sum fun t ht => step t (mem_range.mp ht)).trans_eq
    (by rw [sum_const,card_range,nsmul_eq_mul])

end PolylogExtractors.JointCells.Frame

end

/-! ## Dyadic margins for conversion to ordinary powers -/

section

open Classical
namespace PolylogExtractors.JointCells

variable {p : CellCase} {j : ℕ}

abbrev momentAllowance (p : CellCase) : ℝ :=
  ((2:ℝ)^p.H)^2 * (2*M p)^p.H * (40*M p^2)

theorem M_ge (p : CellCase) : 1 ≤ M p := one_le_pow₀ (by norm_num)
theorem M_pos (p : CellCase) : 0 < M p := zero_lt_one.trans_le (M_ge p)
theorem large (p : CellCase) : 1 ≤ 2*M p :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (M_ge p)
theorem amount (p : CellCase) : 1 ≤ 40*M p^2 :=
  one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (M_ge p))
theorem hpow (p : CellCase) : 1 ≤ ((2:ℝ)^p.H)^2 :=
  one_le_pow₀ (one_le_pow₀ (by norm_num))

theorem precision_cap (h : 4 ≤ p.H) : 4*momentAllowance p ≤ 2^p.precision := by
  have hp : 2+p.H*2 + (1+(p.u+p.r))*p.H + (6+(p.u+p.r)*2) ≤ p.precision := by
    have q := Nat.mul_le_mul_left (p.u+p.r) h
    unfold CellCase.precision scale
    rw [Nat.mul_assoc,Nat.add_assoc (20+_),Nat.mul_add p.H,
      Nat.mul_add p.H 20,Nat.mul_comm p.H (p.u+p.r),Nat.add_mul 1]
    omega
  have g := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hp
  refine le_trans ?_ g
  rw [pow_add,pow_add _ (2+_),pow_add _ 2,pow_add _ 6,pow_mul _ (1+_),pow_add _ 1,
    pow_one,pow_mul _ p.H,pow_mul _ (p.u+p.r)]
  unfold momentAllowance M
  have e : (4:ℝ) = 2^2 := by norm_num
  rw [e]
  simp only [mul_assoc]
  gcongr
  norm_num

theorem fine (h : 4 ≤ p.H) {x : ℝ} (b : x ≤ momentAllowance p) :
    x * ε p ^ 2 ≤ ε p / 4 := by
  have e := precision_cap h
  unfold ε
  rw [div_pow,one_pow,mul_one_div,← div_mul_eq_div_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right (show 4*x ≤ 2^p.precision by linarith)
    (by positivity : (0:ℝ) ≤ 2^p.precision)]

theorem delta_fine (p : CellCase) : δ p ≤ ε p ^ 2 := by
  rw [δ,ε,div_pow,one_pow,← pow_mul]
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))

end PolylogExtractors.JointCells

end

/-! ## Bounding the losses in power comparisons -/

section

open Classical
namespace PolylogExtractors.JointCells

variable {p : CellCase} {j : ℕ}

theorem degree_le (h : j ≤ p.H) : (j:ℝ) ≤ 2^p.H :=
  by exact_mod_cast h.trans (Nat.lt_two_pow_self (n := p.H)).le

theorem power_le (h : j ≤ p.H) :
    (j:ℝ)^2 * (2*M p)^j ≤ momentAllowance p := by
  have mp := M_pos p
  apply le_trans _ (le_mul_of_one_le_right (by positivity) (amount p))
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (degree_le h) _)
    (pow_le_pow_right₀ (large p) h) (by positivity) (by positivity)

theorem order_le (h : j ≤ p.H) : (j:ℝ) ≤ momentAllowance p := by
  have u : 1 ≤ (2:ℝ)^p.H := one_le_pow₀ (by norm_num)
  have m := M_pos p
  refine (degree_le h).trans ?_
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (amount p))
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (large p)))
  exact le_self_pow₀ u (by decide)

theorem level_le (p : CellCase) : 40*M p^2 ≤ momentAllowance p :=
  le_mul_of_one_le_left (by positivity)
    (one_le_mul_of_one_le_of_one_le (hpow p) (one_le_pow₀ (large p)))

theorem lip_le (h : j ≤ p.H) :
    (j:ℝ)*(2*M p)^j * (40*load p) ≤ momentAllowance p := by
  have m := M_pos p
  have u : 1 ≤ (2:ℝ)^p.H := one_le_pow₀ (by norm_num)
  have hl : load p ≤ M p := pow_le_pow_right₀ (by norm_num) (by omega)
  exact mul_le_mul (mul_le_mul ((degree_le h).trans (le_self_pow₀ u (by decide)))
    (pow_le_pow_right₀ (large p) h) (by positivity) (by positivity))
    (mul_le_mul_of_nonneg_left (hl.trans (le_self_pow₀ (M_ge p) (by decide))) (by norm_num))
    (by unfold load; positivity) (by positivity)

end PolylogExtractors.JointCells

end

/-! ## Rescaling falling factorials and comparing their means -/

section

open Classical

namespace PolylogExtractors

namespace Experiment

open Finset ListCase

variable {n d m j k s : ℕ}

/-- Falling factorial as a real polynomial on the natural numbers. -/
theorem desc_step (n j : ℕ) :
    ((n.descFactorial (j+1)):ℝ) = ((n:ℝ)-j)*(n.descFactorial j:ℝ) := by
  rw [Nat.descFactorial_succ,Nat.cast_mul]
  rcases le_or_gt j n with h|h
  · rw [Nat.cast_sub h]
  simp [Nat.descFactorial_eq_zero_iff_lt.mpr h]

theorem falling_control {p H : ℝ} (n j : ℕ) (b : 0 ≤ p) (o : 1 ≤ H)
    (t : p*n ≤ H) :
    |p^j * (n.descFactorial j:ℝ) - (p*n)^j| ≤ (j:ℝ)^2*p*H^j := by
  have hp : 0 ≤ H := zero_le_one.trans o
  induction j with
  | zero => simp
  | succ j ih =>
    have a : p^j * (n.descFactorial j:ℝ) ≤ H^j := by
      apply le_trans (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.descFactorial_le_pow _ _)) (by positivity))
      rw [Nat.cast_pow,← mul_pow]
      exact pow_le_pow_left₀ (by positivity) t _
    rw [desc_step,pow_succ,pow_succ (p*n),pow_succ H,Nat.cast_add,Nat.cast_one]
    have z : p^j * p * (((n:ℝ)-j) * n.descFactorial j) - (p*n)^j*(p*n) =
        (p^j*(n.descFactorial j:ℝ) - (p*n)^j)*(p*n) - p*j*(p^j*(n.descFactorial j:ℝ)) :=
      by ring
    rw [z]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (show 0 ≤ p*n by positivity),
      abs_of_nonneg (by positivity : 0 ≤ p*j*(p^j*(n.descFactorial j:ℝ)))]
    apply (add_le_add (mul_le_mul ih t (by positivity) (by positivity))
      (mul_le_mul_of_nonneg_left a (by positivity))).trans
    have u := mul_le_mul_of_nonneg_left o (show 0 ≤ p*j*H^j by positivity)
    nlinarith only [u,show 0 ≤ p*H^j*H by positivity,show 0 ≤ p*j*H^j*H by positivity]

end Experiment
end PolylogExtractors

end

/-! ## Converting the two ends of the seed replacement -/

section

open Classical
namespace PolylogExtractors.JointCells

variable {p : CellCase} {m : Mode} {q : Frame p m}

theorem fall_difference {j : ℕ} (n : ℕ) {D M : ℝ} (d : 0 < D) (h : 1 ≤ M)
    (t : (n:ℝ) / D ≤ M) :
    |(n.descFactorial j:ℝ) / D^j - ((n:ℝ) / D)^j| ≤ (j:ℝ)^2 * M^j * (1/D) := by
  have e : 1 / D * (n:ℝ) ≤ M := by rwa [one_div,inv_mul_eq_div]
  have a := Experiment.falling_control n j (by positivity) h e
  rw [mul_right_comm]
  simpa only [div_pow,one_pow,one_div,inv_pow,inv_mul_eq_div] using a

theorem power_difference {x y U : ℝ} (u : 1 ≤ U) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (a : x ≤ U) (b : y ≤ U) (j : ℕ) :
    |x^j-y^j| ≤ j*U^j*|x-y| := by
  refine (abs_pow_sub_pow_le x y j).trans ?_
  rw [abs_of_nonneg hx,abs_of_nonneg hy,mul_assoc,mul_comm |x-y|]
  have e : 0 ≤ max x y := hx.trans (le_max_left _ _)
  have z := (pow_le_pow_left₀ e (max_le a b) (j-1)).trans
    (pow_le_pow_right₀ u (Nat.sub_le j 1))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left z (by positivity)) (abs_nonneg _)

end PolylogExtractors.JointCells

end

/-! ## Average loss in the passage to powers of the target -/

section

open Classical
namespace PolylogExtractors.JointCells
namespace Frame

variable {p : CellCase} {m : Mode} {q : Frame p m} {A : Obs p}
  {j : ℕ} {w : p.Trial m → ℝ}

theorem weighted_term {α : Type} [Fintype α] {P : α → Prop} {x y z a : α → ℝ}
    (b : Weight a) (h : ∀ t, P t → |x t - y t| ≤ z t) (u : ∀ t, 0 ≤ z t) :
    |avg fun t => if P t then a t * (x t - y t) else 0| ≤ avg z := by
  refine (Avg.abs_le _).trans (Avg.mono fun t => ?_)
  split
  · next e =>
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (b t)).trans (h t e)
  rw [abs_zero]
  exact u t

theorem trial_powers (kH : 4 ≤ p.H) (small : p.u+p.r ≤ p.small)
    (f : q.Fresh) (b : Weight w) (v : j ≤ p.H) :
    |avg fun z => if q.keep z then
      w z * (q.expected A z ^ j - CellTable.target p m A z ^ j) else 0| ≤ ε p / 4 := by
  have hm := M_pos p
  have a (z : p.Trial m) (e : q.keep z) :
      |q.expected A z ^ j - CellTable.target p m A z ^ j| ≤
        (j:ℝ) * (2*M p)^j * |q.expected A z - CellTable.target p m A z| := by
    rw [target_eq]
    obtain ⟨l,u⟩ := mean_bounds A z.1
    exact power_difference (large p) (by unfold expected D; positivity) l
      (density_cap A e) (u.trans (by linarith only [hm])) j
  refine le_trans (weighted_term b a (fun _ => by positivity)) ?_
  rw [Avg.cmul]
  refine le_trans (mul_le_mul_of_nonneg_left (f.flat small A) (by positivity)) ?_
  rw [← mul_assoc]
  refine le_trans ?_ (fine kH (lip_le v))
  exact mul_le_mul_of_nonneg_left (delta_fine p) (by unfold load; positivity)

theorem trial_falling (kH : 4 ≤ p.H) (b : Weight w) (v : j ≤ p.H)
    (wide : 2*p.precision ≤ q.key.d) :
    |avg fun z => if q.keep z then
      w z * (q.reduced A j z - q.expected A z ^ j) else 0| ≤ ε p / 4 := by
  have hm := M_pos p
  have d : 0 < q.D := by unfold D; positivity
  have a (z : p.Trial m) (e : q.keep z) :
      |q.reduced A j z - q.expected A z ^ j| ≤
        (j:ℝ)^2 * (2*M p)^j * (1/q.D) :=
    fall_difference _ d (large p) (density_cap A e)
  refine le_trans (weighted_term b a (fun _ => by positivity)) ?_
  rw [Avg.const]
  refine le_trans ?_ (fine kH (power_le v))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [D,ε,div_pow,one_pow,← pow_mul]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

end Frame
end PolylogExtractors.JointCells

end

/-! ## Actual total variation is the normalized deficit -/

section

open Classical Finset
namespace PolylogExtractors.JointCells.Frame

variable {p : CellCase} {m : Mode} (q : Frame p m)
  (A : Obs p)

@[expose] def gap (z : p.Trial m) : ℝ := (q.hits A z:ℝ) - CellTable.target p m A z

theorem gap_score (h : p.u+p.r ≤ p.small) (T : p.Row m → Answer p m → ℝ) :
    TV.score (fair p.k₁) (fair p.k₂) (fun _ _ => 1)
      (fun x y => (p.tag m y,A x y)) (fun x y => q.run (x,y)) T =
      avg (fun z => q.gap A z * T z.1 z.2) / load p := by
  simp only [gap,sub_mul,Avg.sub,q.hits_test h,target_test h,← mul_sub,
    mul_div_cancel_left₀ _ (by unfold load; positivity : load p ≠ 0)]
  rw [← Avg.sub,Avg.product]
  simp only [TV.score,mul_one,mul_assoc,← mul_sum,Bit.fair_avg,row]

theorem deficit_eq (h : p.u+p.r ≤ p.small) :
    deficit A (q.hits A) = avg (fun z => pos (q.gap A z)) / load p := by
  have e := q.hits_test h A (fun _ _ => (1:ℝ))
  simp only [mul_one,Avg.const] at e
  have z : avg (q.gap A) = 0 := by unfold gap; rw [Avg.sub,e,total_mean,sub_self]
  have f : (fun u => CellTable.target p m A u - q.hits A u) = fun u => -q.gap A u := by
    funext u
    rw [gap,neg_sub]
  have r : avg (fun u => -q.gap A u) = 0 := by
    simpa only [avg,sum_neg_distrib,neg_div,neg_eq_zero] using z
  simp_rw [deficit,← show ∀ u, -q.gap A u = CellTable.target p m A u - q.hits A u from
    fun u => (congrFun f u).symm]
  rw [positive_avg _ r,positive_avg _ z]
  simp only [abs_neg]

theorem exact_distance (h : p.u+p.r ≤ p.small) :
    distance (fair p.k₁) (fair p.k₂) (fun _ _ => 1)
      (fun x y => (p.tag m y,A x y)) (fun x y => q.run (x,y)) = deficit A (q.hits A) := by
  rw [q.deficit_eq A h]
  apply le_antisymm
  · obtain ⟨T,b,e⟩ := TV.optimal (fair p.k₁) (fair p.k₂) (fun _ _ => 1)
      (fun x y => (p.tag m y,A x y)) (fun x y => q.run (x,y))
    rw [← e,q.gap_score A h]
    refine div_le_div_of_nonneg_right (Avg.mono fun z => ?_) (by unfold load; positivity)
    rcases le_total 0 (q.gap A z) with a|a
    · exact (mul_le_of_le_one_right a (b _ _).2).trans (le_max_left _ _)
    exact (mul_nonpos_of_nonpos_of_nonneg a (b _ _).1).trans (le_max_right _ _)
  let T := fun r z => flag (q.gap A (r,z))
  have b : ∀ r z, 0 ≤ T r z ∧ T r z ≤ 1 := fun _ _ => flag_mem _
  have t := TV.bounded (p := fair p.k₁) (q := fair p.k₂) (w := fun _ _ => 1)
    (keep := fun x y => (p.tag m y,A x y)) (out := fun x y => q.run (x,y)) b
  rw [q.gap_score A h] at t
  simpa only [T,mul_flag] using t

end PolylogExtractors.JointCells.Frame

end
