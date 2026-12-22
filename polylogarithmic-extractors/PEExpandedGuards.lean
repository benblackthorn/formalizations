module

public import PEJointChangesPreferred

public section
noncomputable section

/-! # Uniform upper bounds on seed probabilities -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

namespace Basic

theorem light (h : q.Basic) (s : q.Ω) : q.prob s.val ≤ 2/2^q.p.d := by
  by_cases f : q.extra = false
  · rw [h.base_prob f]
    have e : q.p.τ q.extra * mark s.val ≤ 1 := (abs_le.mp (q.bias_le s)).2
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have r : ((2:ℝ)^q.p.d)^2 ≤ 2^q.p.e := by rw [e,pow_add,sq]
  have w := (abs_le.mp (h.close s)).2
  rw [bias_zero _ (Bool.eq_true_of_not_eq_false f),add_zero,one_mul,h.cap_ratio,width] at w
  have t : (2:ℝ)^q.p.d/2 + 1 ≤ q.p.share q.extra * 2^q.p.d := by
    rw [Bool.eq_true_of_not_eq_false f]
    apply le_trans _ (mul_le_mul_of_nonneg_right h.scale.half_keep (by positivity))
    field_simp
    exact le_rfl
  apply le_trans (sub_le_iff_le_add.mp w)
  apply le_trans (add_le_add (one_div_le_one_div_of_le (by positivity) r)
    (one_div_le_one_div_of_le (by positivity) t))
  have l : (1:ℝ) ≤ 2^q.p.d := one_le_pow₀ (by norm_num)
  field_simp
  linarith

theorem close_all (h : q.Basic) :
    ∑ s : q.Ω, |q.prob s.val-(1 + q.bias s)*(q.capacity s.val/Nat.card q.Cell)| ≤ q.p.δ := by
  have a := sum_le_sum (s := univ) fun s _ => h.close s
  rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
    ← div_eq_mul_one_div] at a
  refine a.trans ?_
  have l : (Nat.card q.Ω:ℝ) ≤ 2^q.p.d := by exact_mod_cast q.seeds_le
  rw [δ,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply (mul_le_mul_of_nonneg_right l (by positivity)).trans
  rw [← pow_add]
  have := h.scale.sizes
  exact pow_le_pow_right₀ (by norm_num) (by unfold e; omega)

end Basic

end PolylogExtractors.Expanded.Experiment

end

/-! ## Formal label counts and the available cells -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

theorem count_rows (q : Experiment) : q.base * Nat.card q.Label = 2^q.p.k :=
  div_mul_cancel₀ _ q.label_pos.ne'

theorem count_cells (q : Experiment) : q.lam * Nat.card q.Cell = q.base :=
  div_mul_cancel₀ _ q.cell_pos.ne'

theorem rate (q : Experiment) :
    q.lam = (2:ℝ)^q.p.k / 2^q.p.obs /
      (((Nat.card q.Cell:ℝ)+1)^q.p.t * Nat.card q.Cell) := by
  rw [lam,base,labels,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_add,
    Nat.cast_one,div_mul_eq_div_div,div_mul_eq_div_div]

namespace Basic

/-- The observation consumes exactly its width in the exponent of the mean. -/
theorem effective_rate (h : q.Basic) :
    q.lam = (2:ℝ)^q.p.effective / (((Nat.card q.Cell:ℝ)+1)^q.p.t * Nat.card q.Cell) := by
  rw [q.rate,← h.scale.effective_add_obs,pow_add,mul_div_cancel_right₀ _ (by positivity)]

theorem between (h : q.Basic) :
    q.p.k ≤ q.p.obs + q.p.m*q.p.t + (q.p.m + (2*q.p.b+q.p.t)) := by
  have k := h.scale.effective_add_obs
  have g := h.scale.ent.2
  rw [mul_add,add_mul,one_mul,mul_comm q.p.t,mul_one] at g
  omega

theorem row_sizes (h : q.Basic) :
    (2:ℝ)^(q.p.obs + q.p.m*q.p.t) ≤ Nat.card q.Label ∧
    (Nat.card q.Label:ℝ) ≤ 2^(q.p.obs + (q.p.m+2)*q.p.t) := by
  rw [labels,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_add,Nat.cast_one,
    pow_add (2:ℝ) q.p.obs,pow_add (2:ℝ) q.p.obs,pow_mul,pow_mul]
  have z := h.band
  have f : q.l ≤ q.p.m+1 := by unfold l; cases q.extra <;> simp
  have t := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) f
  have v : 1 ≤ (2:ℝ)^(q.p.m+1) := one_le_pow₀ (by norm_num)
  rw [pow_succ (2:ℝ) (q.p.m+1)]
  constructor <;> apply mul_le_mul_of_nonneg_left _ (by positivity) <;>
    exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem row_upper (h : q.Basic) : q.base ≤ 2^(q.p.m+(2*q.p.b+q.p.t)) := by
  rw [base,div_le_iff₀ q.label_pos]
  apply le_trans _ (mul_le_mul_of_nonneg_left h.row_sizes.1 (by positivity))
  rw [← pow_add,add_comm]
  exact pow_le_pow_right₀ (by norm_num) h.between

end Basic

end PolylogExtractors.Expanded.Experiment

end

/-! ## The cost of rounding and the extra cell -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

theorem slots_ratio {M : ℝ} (p : 0 < M) (t : ℕ) :
    1 - t/M ≤ (M/(M+1))^t := by
  have u : 1/(M+1) ≤ 1 :=
    (div_le_iff₀ (by positivity : 0 < M+1)).mpr (by linarith)
  have v : M/(M+1) = 1 + -(1/(M+1)) := by field_simp; ring
  have k := one_div_le_one_div_of_le p (show M ≤ M+1 by linarith)
  rw [v]
  refine le_trans ?_ (one_add_mul_le_pow (by linarith) _)
  rw [div_eq_mul_one_div (t:ℝ)]
  linarith [mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (α := ℝ) t)]

theorem allowed_rate (h : q.Basic) (v : q.p.second) :
    q.p.eps * (2^q.p.slack * q.p.share true^(q.p.t+1)) ≤ 9/20*q.p.increment := by
  have r : q.p.eps * 2^q.p.slack * q.p.preferred^(q.p.t+1) ≤ 4/9*q.p.increment :=
    (div_le_iff₀ h.scale.increment_pos).mp v.2
  have e := q.p.eps_pos
  have k := mul_le_mul_of_nonneg_left (h.scale.rounded_power v.1)
    (show 0 ≤ q.p.eps * 2^q.p.slack by positivity)
  linarith only [r,k,h.scale.increment_pos]

theorem Basic.extra_capacity (h : q.Basic) (e : q.extra = true) :
    (Nat.card q.Cell:ℝ)^(q.p.t+1) / 2^q.p.effective =
      8*q.p.eps^2*(2^q.p.slack*q.p.share true^(q.p.t+1)) := by
  have a : ((2:ℝ)^(q.p.m+1))^(q.p.t+1)*(2^q.p.b)^2 = 2^q.p.effective*8*2^q.p.slack := by
    rw [show (8:ℝ) = 2^3 by norm_num,← pow_mul,← pow_mul,← pow_add,← pow_add,← pow_add,
      mul_comm (q.p.m+1),mul_comm q.p.b,h.scale.ranges.2.2.2]
  rw [h.alphabet,l,e,show Bool.toNat true = 1 by rfl,mul_pow,show q.p.eps = 1/(2:ℝ)^q.p.b by rfl]
  field_simp
  linear_combination q.p.share true^(q.p.t+1) * a

theorem Basic.inverse_rate (h : q.Basic) (e : q.extra = true) (v : q.p.second) :
    1/q.lam ≤ 37/10*q.p.eps*q.p.increment := by
  let M := (Nat.card q.Cell:ℝ)
  have m : 0 < M := q.cell_pos
  have f : 1-q.p.δ ≤ (M/(M+1))^q.p.t := by
    apply le_trans _ (slots_ratio m q.p.t)
    apply sub_le_sub_left
    exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      h.band.1).trans h.scale.deep
  have c : 1/q.lam * (M/(M+1))^q.p.t = M^(q.p.t+1)/2^q.p.effective := by
    rw [h.effective_rate]
    change 1/((2:ℝ)^q.p.effective/((M+1)^q.p.t*M)) * _ = _
    rw [div_pow,pow_succ M]
    field_simp
  rw [h.extra_capacity e] at c
  have k : 999/1000 ≤ (M/(M+1))^q.p.t := by linarith only [f,h.scale.smaller]
  have d := mul_le_mul_of_nonneg_left k (one_div_nonneg.mpr q.lam_pos.le)
  rw [c] at d
  have r := mul_le_mul_of_nonneg_left (allowed_rate h v) q.p.eps_pos.le
  linarith only [d,r,mul_pos q.p.eps_pos h.scale.increment_pos]

end PolylogExtractors.Expanded.Experiment

end

/-! ## Occupancy at lengths `m` and `m+1` -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

/-- Effective entropy left after allocating `m` bits to each of the `t+1` outputs. -/
@[expose] def exponent (q : Experiment) := q.p.effective - (q.p.t+1)*q.p.m

namespace Basic

theorem lam_base (h : q.Basic) (e : q.extra = false) :
    q.lam = ((Nat.card q.Cell:ℝ)/(Nat.card q.Cell+1))^q.p.t * 2^q.exponent := by
  let M := (Nat.card q.Cell:ℝ)
  have g : 0 < M := q.cell_pos
  have u : (q.p.t+1)*q.p.m ≤ q.p.effective := by
    have := h.scale.ent
    have := h.scale.accuracy
    omega
  have a : M^(q.p.t+1)*2^q.exponent = 2^q.p.effective := by
    unfold M
    rw [h.base_alphabet e,← pow_mul,← pow_add,mul_comm q.p.m,exponent,Nat.add_sub_of_le u]
  rw [h.effective_rate,← a]
  change M^(q.p.t+1)*2^q.exponent / ((M+1)^q.p.t*M) = (M/(M+1))^q.p.t * _
  rw [div_pow,pow_succ]
  field_simp

theorem lam_interval (h : q.Basic) (e : q.extra = false) :
    (1-q.p.δ)*2^q.exponent ≤ q.lam ∧ q.lam ≤ 2^q.exponent := by
  have p := q.cell_pos
  have k := (div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) q.p.t) (by positivity)
    h.band.1).trans h.scale.deep
  rw [h.lam_base e]
  refine ⟨mul_le_mul_of_nonneg_right
    ((sub_le_sub_left k 1).trans (slots_ratio p _)) (by positivity),?_⟩
  apply mul_le_of_le_one_left (by positivity)
  exact pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith))

theorem lam_lower (h : q.Basic) : 1/2 ≤ q.lam := by
  by_cases e : q.extra = false
  · have a : 1/2 ≤ 1-q.p.δ := by linarith only [h.scale.smaller]
    exact a.trans ((le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))).trans
      (h.lam_interval e).1)
  have g := Bool.eq_true_of_not_eq_false e
  have t := h.more g
  have inc := h.scale.increment_pos
  have a : q.p.eps * q.p.increment ≤ (1/2)*(1/2) :=
    mul_le_mul h.scale.eps_bound (t.1.trans h.scale.eps_bound) inc.le (by norm_num)
  have b : 1/q.lam ≤ 2 := by linarith only [h.inverse_rate g t,a]
  linarith only [(div_le_iff₀ q.lam_pos).mp b]

end Basic

end PolylogExtractors.Expanded.Experiment

end

/-! ## Translate the recorded hashes and recover the unique label -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

/-- The specified seed, viewed in its actual image. -/
@[expose] def seedAt (q : Experiment) (z : Word q.p.n) : q.Ω :=
  q.pull (q.G z)

/-- The i-th argument supplied by the two changes. -/
@[expose] def rival (q : Experiment) (i : Fin q.p.t) (x : Word q.p.k) (y : Word q.ky) :=
  q.f i (q.X x) + q.g i (q.Y y)

/-- The argument whose value is being extracted. -/
@[expose] def main (q : Experiment) (x : Word q.p.k) (y : Word q.ky) := q.X x + q.Y y

/-- The seed and hash placed on a cell by a first coordinate. -/
@[expose] def locate (q : Experiment) (s : q.Ω) (x : Word q.p.n) : q.Cell :=
  ⟨s,q.hash s.val x⟩

/-- Retain the observation and subtract the known hash contributions from the reports. -/
@[expose] def label (q : Experiment) (x : Word q.p.k) (y : Word q.ky) : q.Label :=
  ⟨q.A x y,fun i => if q.rival i x y = q.main x y then none
    else some (q.locate (q.seedAt (q.rival i x y)) (q.f i (q.X x)))⟩

theorem label_fits (q : Experiment) (x : Word q.p.k) (y : Word q.ky) :
    q.inA (q.label x y) x ∧ q.agrees (q.label x y) x y := by
  refine ⟨?_,rfl,?_⟩
  · intro i c h
    dsimp only [label] at h
    split at h
    · contradiction
    cases Option.some.inj h
    rfl
  intro i
  dsimp only [label]
  by_cases e : q.rival i x y = q.main x y
  · rw [ite_eq_left e]
    exact e
  rw [ite_eq_right e]
  exact ⟨e,rfl⟩

theorem fitted (q : Experiment) (x : Word q.p.k) (y : Word q.ky) (a : q.Label) :
    q.inA a x ∧ q.agrees a x y ↔ q.label x y = a := by
  refine ⟨fun ⟨b,c⟩ => ?_,fun h => h ▸ q.label_fits x y⟩
  refine Prod.ext c.1 ?_
  funext i
  have u := c.2 i
  dsimp only [label]
  cases g : a.2 i with
  | none =>
    rw [g] at u
    exact ite_eq_left u
  | some z =>
    rw [g] at u
    have t : q.rival i x y ≠ q.main x y ∧ q.S (q.rival i x y) = z.1.val := u
    rw [ite_eq_right t.1]
    have e : q.seedAt (q.rival i x y) = z.1 := Subtype.ext t.2
    rw [e,locate,b i z g]

theorem counted (q : Experiment) (a : q.Label) (y : Word q.ky) :
    q.N (y,a) = ∑ x, if q.label x y = a then 1 else 0 := by
  rw [N,Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp only [fitted]
  rw [← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : q.label x y = a <;> simp [e]

theorem sum_N (q : Experiment) (y : Word q.ky) :
    ∑ a, q.N (y,a) = 2^q.p.k := by
  simp only [q.counted]
  rw [sum_comm]
  trans ∑ _ : Word q.p.k, (1:ℝ)
  · refine sum_congr rfl fun x _ => ?_
    refine (sum_eq_single_of_mem (q.label x y) (mem_univ _) ?_).trans ?_
    · intro i _ u
      exact ite_eq_right (Ne.symm u)
    exact ite_eq_left rfl
  simp

theorem N_nn (q : Experiment) (r : q.Row) : 0 ≤ q.N r := Nat.cast_nonneg _

theorem sum_bar (q : Experiment) : ∑ a, q.bar a = 2^q.p.k := by
  unfold bar
  rw [← Avg.sum]
  simp only [sum_N,Avg.const]

theorem bar_nn (q : Experiment) (a : q.Label) : 0 ≤ q.bar a :=
  Avg.nonneg fun y => q.N_nn (y,a)

theorem normalized (q : Experiment) : avg q.v = 1 := by
  rw [Avg.product]
  refine (Avg.cong (g := fun _ => 1) fun y => ?_).trans (Avg.const 1)
  simp only [v,avg,← sum_div,sum_N,← Nat.card_eq_fintype_card]
  rw [div_eq_iff q.label_pos.ne',div_eq_iff q.base_pos.ne',one_mul,mul_comm,q.count_rows]

theorem relation (q : Experiment) (r : q.Row) : q.mean r = q.lam*q.v r := by
  rw [mean,lam,v]
  have b := q.base_pos
  have c := q.cell_pos
  field_simp

end PolylogExtractors.Expanded.Experiment

end

/-! # Counting labels supported by a point -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

/-- The observation, markers and seeds remaining after the reported hashes are erased. -/
abbrev Shape (q : Experiment) := Word q.p.obs × (Fin q.p.t → Option q.Ω)

/-- Size before testing the second input. -/
@[expose] def extent (q : Experiment) (a : q.Label) : ℝ :=
  Nat.card {x // q.inA a x}

/-- Erase the reported hash values. -/
@[expose] def erase (q : Experiment) (a : q.Label) : q.Shape :=
  (a.1,fun i => (a.2 i).map Prod.fst)

theorem unshift {a : q.Label} {x : Word q.p.k} (b : q.inA a x) (i : Fin q.p.t) :
    ((q.erase a).2 i).map (fun s => q.locate s (q.f i (q.X x))) = a.2 i := by
  dsimp only [erase]
  cases e : a.2 i with
  | none => rfl
  | some z =>
    change some ⟨z.1,q.hash z.1.val (q.f i (q.X x))⟩ = some z
    rw [b i z e]

theorem identified {x : Word q.p.k} {a b : q.Label}
    (u : q.inA a x) (v : q.inA b x) (e : q.erase a = q.erase b) : a = b := by
  have obs := congrArg Prod.fst e
  refine Prod.ext obs ?_
  funext i
  exact ((unshift u i).symm.trans (by rw [e])).trans (unshift v i)

private theorem sum_extent (V : Finset q.Label) :
    ∑ a ∈ V, q.extent a = ∑ x, ((V.filter fun a => q.inA a x).card:ℝ) := by
  have e (a : q.Label) : q.extent a = ∑ x, if q.inA a x then 1 else 0 := by
    rw [extent,Nat.card_eq_fintype_card,Fintype.card_subtype,sum_boole]
  simp only [e]
  rw [sum_comm]
  simp only [sum_boole]

/-- At a fixed first index each shape has one completion, before testing agreement. -/
theorem appearances_eq (q : Experiment) :
    (∑ a, q.extent a) = 2^q.p.k * q.shapes := by
  have count (x : Word q.p.k) :
      (univ.filter fun a => q.inA a x).card = Fintype.card q.Shape := by
    rw [← card_univ]
    refine card_bij (fun a _ => q.erase a) (fun _ _ => mem_univ _)
      (fun _ h _ k => identified (mem_filter.mp h).2 (mem_filter.mp k).2) ?_
    rintro ⟨u,f⟩ _
    let a : q.Label := (u,fun i => (f i).map fun s => q.locate s (q.f i (q.X x)))
    refine ⟨a,mem_filter.mpr ⟨mem_univ _,?_⟩,Prod.ext rfl ?_⟩
    · intro i z h
      dsimp only [a] at h
      obtain ⟨s,_,rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
    funext i
    dsimp only [erase,a]
    cases f i <;> rfl
  rw [sum_extent]
  simp only [count,sum_const,card_univ,nsmul_eq_mul,TV.card_real]
  rw [Fintype.card_prod,Nat.cast_mul,TV.card_real,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_option,Nat.cast_pow,Nat.cast_add,Nat.cast_one,add_comm,shapes,
    Nat.card_eq_fintype_card]

theorem appearances (q : Experiment) :
    (∑ a, q.extent a) ≤ 2^q.p.k * q.shapes :=
  q.appearances_eq.le

end PolylogExtractors.Expanded.Experiment

end

/-! ## Row and point masses before a seed comparison -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

/-- First cutoff. -/
@[expose] def funded (q : Experiment) (a : q.Label) : Prop :=
  q.p.δ*q.base ≤ q.bar a

/-- Second cutoff. -/
@[expose] def large (q : Experiment) (r : q.Row) : Prop :=
  q.p.δ*q.bar r.2 ≤ q.N r

/-- Avoid every reported seed. -/
@[expose] def fresh (q : Experiment) (a : q.Label) (s : q.Ω) : Prop :=
  ∀ i w, a.2 i = some w → s ≠ w.1

/-- The surviving set of first indices before asking for the seed reports. -/
@[expose] def bucket (q : Experiment) (a : q.Label) (z : q.Cell) :=
  univ.filter fun x => q.inA a x ∧ q.hash z.1.val (q.X x) = z.2 ∧ q.trim a z x

theorem shape_pos (q : Experiment) : 0 < q.shapes := by unfold shapes; positivity

theorem wt_nn (q : Experiment) (a : q.Label) (x : Word q.p.k) : 0 ≤ q.wt a x :=
  Avg.nonneg fun _ => by split <;> simp

theorem wt_one (q : Experiment) (a : q.Label) (x : Word q.p.k) : q.wt a x ≤ 1 :=
  Avg.le fun _ => by split <;> simp

theorem wt_zero {a : q.Label} {x : Word q.p.k} (h : ¬q.inA a x) : q.wt a x = 0 := by
  simp [wt,h,Avg.czero]

theorem bar_sum (q : Experiment) (a : q.Label) : ∑ x, q.wt a x = q.bar a := by
  unfold wt bar
  rw [← Avg.sum]
  exact Avg.cong fun y => by simp only [fitted,counted]

theorem funded.pos {a : q.Label} (h : q.funded a) : 0 < q.bar a :=
  lt_of_lt_of_le (mul_pos (precision _) q.base_pos) h

theorem live.pos {r : q.Row} {z : q.Cell} (h : q.live r z) : 0 < q.N r :=
  lt_of_lt_of_le (mul_pos (precision _) (funded.pos h.1)) h.2.1

theorem label_weight {r : q.Row} (a : q.funded r.2) (b : q.large r) :
    q.p.δ * (q.p.δ*q.base) ≤ q.N r :=
  (mul_le_mul_of_nonneg_left a (precision _).le).trans b

end PolylogExtractors.Expanded.Experiment

end

/-! ## A degree bound for every surviving hash fiber -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

/-- Uniform upper bound on the trimmed fiber. -/
@[expose] def degree (q : Experiment) (a : q.Label) (s : q.p.Code) :=
  4*q.shapes*q.bar a/(q.p.δ*q.capacity s)

theorem degree_nn (q : Experiment) (a : q.Label) (s : q.p.Code) : 0 ≤ q.degree a s :=
  div_nonneg (mul_nonneg (mul_nonneg (by norm_num) q.shape_pos.le) (q.bar_nn _))
    (mul_pos (precision _) (q.capacity_pos _)).le

theorem regular {a : q.Label} {z : q.Cell} (h : q.funded a)
   :
    ((q.bucket a z).card:ℝ) * (q.p.δ/q.shapes/q.bar a) ≤ 2/q.capacity z.1.val := by
  have v (x) (j : x ∈ q.bucket a z) :
      q.p.δ / q.shapes ≤ q.wt a x ∧ (∑ u, if q.hash z.1.val (q.X u) = z.2 then
        q.wt a u / q.bar a else 0) ≤ 2 / q.capacity z.1.val := by
    exact (mem_filter.mp j).2.2.2
  rcases (q.bucket a z).eq_empty_or_nonempty with f|⟨x,j⟩
  · rw [f,card_empty,Nat.cast_zero,zero_mul]
    exact div_nonneg (by norm_num) (q.capacity_pos _).le
  apply le_trans _ (v x j).2
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum fun u t =>
    div_le_div_of_nonneg_right (v u t).1 h.pos.le) ?_
  rw [← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg
  · exact fun u t => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp t).2.2.1⟩
  exact fun u _ _ => div_nonneg (q.wt_nn _ _) h.pos.le

theorem degree_bound {a : q.Label} (b : q.funded a) (z : q.Cell) :
    ((q.bucket a z).card:ℝ) ≤ q.degree a z.1.val := by
  have p := q.shape_pos
  have u := precision q.p
  have c := q.capacity_pos z.1.val
  have g := b.pos
  unfold degree
  have z' := regular (z := z) b
  field_simp at z' ⊢
  nlinarith [mul_pos p g]

end PolylogExtractors.Expanded.Experiment

end

/-! ## Reading the changed entries of a label -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

/-- Indices of changed arguments, whose reports contain an output. -/
abbrev Active (q : Experiment) (a : q.Label) := {i // (a.2 i).isSome}

/-- Indices marked as unchanged, with no output recorded. -/
abbrev Fixed (q : Experiment) (a : q.Label) := {i // a.2 i = none}

/-- Seed recorded at a changed argument. -/
@[expose] def target (q : Experiment) (a : q.Label) (i : q.Active a) :=
  ((a.2 i.val).get i.property).1

theorem entry (q : Experiment) (a : q.Label) (i : q.Active a) :
    a.2 i.val = some ((a.2 i.val).get i.property) := (Option.some_get _).symm

theorem participation (q : Experiment) (a : q.Label) : Fintype.card (q.Active a) ≤ q.p.t :=
  (Fintype.card_subtype_le _).trans (Fintype.card_fin _).le

theorem match_label (q : Experiment) (a : q.Label) (x : Word q.p.k) (y : Word q.ky) :
    q.agrees a x y ↔ q.A x y = a.1 ∧ (∀ i : q.Fixed a, q.rival i.val x y = q.main x y) ∧
      ∀ i : q.Active a, q.rival i.val x y ≠ q.main x y ∧
        q.seedAt (q.rival i.val x y) = q.target a i := by
  unfold agrees
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    constructor
    · intro i
      have u := h i.val
      rw [i.property] at u
      exact u
    intro i
    have u := h i.val
    rw [q.entry a i] at u
    exact ⟨u.1,Subtype.ext u.2⟩
  intro h i
  cases e : a.2 i with
  | none => exact h.1 ⟨i,e⟩
  | some z =>
    let l : q.Active a := ⟨i,by simp [e]⟩
    have u := h.2 l
    have r : z.1 = q.target a l :=
      congrArg Prod.fst (Option.some.inj (e.symm.trans (q.entry a l)))
    exact ⟨u.1,congrArg Subtype.val (u.2.trans r.symm)⟩

theorem split_eq (q : Experiment) (i : Fin q.p.t) (x z : Word q.p.k) (y : Word q.ky) :
    q.f i (q.X x) - q.X z = q.Y y - q.g i (q.Y y) ↔ q.rival i x y = q.main z y := by
  unfold rival main
  rw [sub_eq_sub_iff_add_eq_add,add_comm (q.Y y)]

/-- The centered seed equation as a function of the raw word. -/
@[expose] def diff (q : Experiment) (s : q.Ω) (w : Word q.p.e) : ℝ :=
  (if q.pull w = s then 1 else 0) - q.prob s.val

theorem prob_le (q : Experiment) (s : q.Ω) : q.prob s.val ≤ 1 :=
  (single_le_sum (f := fun i : q.Ω => q.prob i.val)
    (fun _ _ => q.prob_nn _) (mem_univ s)).trans_eq q.sum_prob

theorem diff_le (q : Experiment) (s : q.Ω) : Weight (q.diff s) := by
  intro w
  have a := q.prob_le s
  have b := q.prob_nn s.val
  rw [diff,abs_le]
  split <;> constructor <;> linarith

theorem avg_hit (q : Experiment) (s : q.Ω) :
    avg (fun w => if q.pull w = s then 1 else 0) = q.prob s.val := by
  rw [q.by_seed (fun z => if z = s then 1 else 0)]
  simp

end PolylogExtractors.Expanded.Experiment

end

/-! ## Additional equality and inequality tests in the tuple experiment -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

variable {ι : Type} [Fintype ι]

/-- Indices other than the selected index. -/
abbrev Others (u : ι) := {i // i ≠ u}

/-- Other honest seeds followed by all reported seeds. -/
abbrev Raw (q : Experiment) (a : q.Label) (u : ι) :=
  Others u ⊕ (ι × q.Active a)

/-- Extra inequalities. We charge the self tests too, including the
    redundant tests at the distinguished coordinate. -/
@[expose] def guards (q : Experiment) (a : q.Label) (P : ι → ι → Prop) :=
  univ.filter (fun z : ι × ι × q.Active a => z.1 = z.2.1 ∨ P z.1 z.2.1)

theorem raw_size (q : Experiment) (a : q.Label) (u : ι) (l : Fintype.card ι ≤ 2) :
    Fintype.card (q.Raw a u) ≤ q.p.need.R := by
  unfold Raw
  rw [Fintype.card_sum,Fintype.card_prod]
  have c : Fintype.card (Others u) ≤ 1 := by
    rw [Fintype.card_subtype_compl (fun i => i = u),Fintype.card_subtype_eq]
    omega
  have t := Nat.mul_le_mul l (q.participation a)
  change _ ≤ 2*q.p.t+1
  omega

theorem guard_size (q : Experiment) (a : q.Label) (P : ι → ι → Prop)
    (l : Fintype.card ι ≤ 2) :
    (q.guards a P).card ≤ 4*q.p.t := by
  apply (card_le_univ _).trans
  rw [Fintype.card_prod,Fintype.card_prod,← Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul l l) (q.participation a)

/-- The inequalities exclude all crossings requested by P. -/
@[expose] def safe (q : Experiment) (a : q.Label) (P : ι → ι → Prop)
    (x : ι → Word q.p.k) (y : Word q.ky) : Prop :=
  ∀ u v, P u v → ∀ i : q.Active a, q.rival i.val (x v) y ≠ q.main (x u) y

/-- Left contribution to a retained main or changed argument. -/
@[expose] def recordL (q : Experiment) (a : q.Label) (u : ι)
    (x : ι → Word q.p.k) (i : q.Raw a u) : Word q.p.n :=
  Sum.elim (fun j => q.X (x j.val)) (fun z => q.f z.2.val (q.X (x z.1))) i

/-- Right contribution to a retained main or changed argument. -/
@[expose] def recordR (q : Experiment) (a : q.Label) (u : ι)
    (y : Word q.ky) (i : q.Raw a u) : Word q.p.n :=
  Sum.elim (fun _ => q.Y y) (fun z => q.g z.2.val (q.Y y)) i

/-- Displacement of a left argument under the specified change. -/
@[expose] def markL (q : Experiment) (a : q.Label) (x : ι → Word q.p.k)
    (j : ι × q.Fixed a) := q.f j.2.val (q.X (x j.1)) - q.X (x j.1)

/-- Negative displacement of a right argument under the specified change. -/
@[expose] def markR (q : Experiment) (a : q.Label) (y : Word q.ky)
    (j : ι × q.Fixed a) := q.Y y - q.g j.2.val (q.Y y)

/-- Left difference between a changed argument and a specified main argument. -/
@[expose] def guardL (q : Experiment) (a : q.Label) (x : ι → Word q.p.k)
    (j : ι × ι × q.Active a) := q.f j.2.2.val (q.X (x j.2.1)) - q.X (x j.1)

/-- Right difference tested against the corresponding left difference. -/
@[expose] def guardR (q : Experiment) (a : q.Label) (y : Word q.ky)
    (j : ι × ι × q.Active a) := q.Y y - q.g j.2.2.val (q.Y y)

/-- All seed words at active indices decode to the seeds recorded in the label. -/
@[expose] def acceptable (q : Experiment) (a : q.Label) (u : ι)
    (w : q.Raw a u → Word q.p.e) :=
  ∀ v (i : q.Active a), q.pull (w (.inr (v,i))) = q.target a i

theorem screens (h : q.Basic) (a : q.Label) (P : ι → ι → Prop) (u : ι)
    (z : ∀ v, P u v) (x : ι → Word q.p.k) (ix : Function.Injective x) (y : Word q.ky) :
    ((∀ v, q.agrees a (x v) y) ∧ q.safe a P x y) ↔
      ((∀ v, q.A (x v) y = a.1) ∧ q.markL a x = q.markR (ι := ι) a y ∧
        (∀ j ∈ q.guards a P, q.guardL a x j ≠ q.guardR a y j) ∧
        ∀ i, q.recordL a u x i + q.recordR a u y i ≠ q.X (x u) + q.Y y) ∧
      q.acceptable a u (fun i => q.G (q.recordL a u x i + q.recordR a u y i)) := by
  simp only [match_label]
  constructor
  · rintro ⟨m,b⟩
    refine ⟨⟨fun v => (m v).1,funext fun j => (q.split_eq _ _ _ _).mpr ((m _).2.1 _),?_,?_⟩,
      fun v i => ((m v).2.2 i).2⟩
    · rintro ⟨w,v,i⟩ k
      rw [guardL,guardR,ne_eq,q.split_eq]
      rcases (mem_filter.mp k).2 with g|g
      · change w = v at g
        subst w
        exact ((m v).2.2 i).1
      exact b w v g i
    rintro (i|⟨v,i⟩)
    · exact fun e => i.property (ix (h.injX (add_right_cancel e)))
    exact b _ _ (z v) i
  rintro ⟨⟨o,r,g,_⟩,v⟩
  have d (w l : ι) (e : w = l ∨ P w l) (i : q.Active a) :
      q.rival i.val (x l) y ≠ q.main (x w) y :=
    fun b => g (w,l,i) (mem_filter.mpr ⟨mem_univ _,e⟩) ((q.split_eq _ _ _ _).mpr b)
  exact ⟨fun l => ⟨o l,fun i => (q.split_eq _ _ _ _).mp (congrFun r (l,i)),
    fun i => ⟨d _ _ (Or.inl rfl) i,v _ _⟩⟩,fun w l e => d w l (Or.inr e)⟩

end PolylogExtractors.Expanded.Experiment

end
