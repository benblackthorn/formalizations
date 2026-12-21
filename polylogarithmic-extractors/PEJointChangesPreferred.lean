module

public import PEJointChangesAlphabet

public section
noncomputable section

/-! # Rounding the preferred number of names -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges.Plan.Setup

variable {v : Plan}

private theorem fraction {D E t : ℕ} (p : E ≤ D) (h : 0 < t) :
    let a : ℝ := D-E
    let s : ℝ := ↑(D-(E-((D-E)/t+1)))
    min (D:ℝ) (a+a/t) ≤ s ∧ s ≤ a+a/t+1 := by
  let u := (D-E)/t
  have aux (r s j : ℕ) (a : s ≤ r) : r-(s-(j+1)) = min r (r-s+j+1) := by
    rcases le_total (j+1) s with w|w
    · rw [min_eq_right (by omega)]; omega
    rw [min_eq_left (by omega)]; omega
  have g : D-(E-((D-E)/t+1)) = min D (D-E+u+1) := aux _ _ u p
  dsimp only
  rw [g,Nat.cast_min,Nat.cast_add,Nat.cast_add,Nat.cast_sub p,Nat.cast_one]
  have r : (0:ℝ) < t := by exact_mod_cast h
  have e : (t:ℝ)*u ≤ D-E := by
    rw [← Nat.cast_sub p]
    exact_mod_cast Nat.mul_div_le (D-E) t
  have f : (D:ℝ)-E ≤ t*((u:ℝ)+1) := by
    rw [← Nat.cast_sub p]
    exact_mod_cast (Nat.lt_mul_div_succ (D-E) h).le
  constructor
  · apply min_le_min le_rfl
    linarith only [(div_le_iff₀' r).mpr f]
  · refine le_trans (min_le_right _ _) ?_
    linarith only [(le_div_iff₀' r).mpr e]

theorem preferred_bounds (h : v.Setup) (g : v.increment ≤ v.eps) :
    v.preferred ≤ v.share true ∧ v.share true ≤ v.preferred + 1/2^v.d := by
  have l := h.ordered.2.1
  have m := fraction (D := 2^v.d) (E := 2^(v.d-v.b))
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)) h.changes
  change min (↑(2^v.d:ℕ):ℝ) _ ≤ (v.keep:ℝ) ∧ (v.keep:ℝ) ≤ _ at m
  rw [v.share_keep] at m
  push_cast at m
  have a : (2:ℝ)^(v.d-v.b) = v.eps*2^v.d := by
    rw [eps,ListCase.eps,one_div,← div_eq_inv_mul,eq_div_iff (by positivity),← pow_add,
      Nat.sub_add_cancel (by unfold Plan.b at *; omega)]
  have t : (2:ℝ)^v.d-2^(v.d-v.b) + (2^v.d-2^(v.d-v.b))/v.t =
      v.preferred * 2^v.d := by
    rw [a,preferred,ListCase.preferred,ListCase.increment,t]
    ring
  rw [t,min_eq_right (mul_le_of_le_one_left (by positivity)
    (show v.preferred ≤ 1 by
      unfold preferred ListCase.preferred; unfold increment eps at *; linarith))] at m
  constructor
  · exact (mul_le_mul_iff_left₀ (by positivity : 0 < (2:ℝ)^v.d)).mp m.1
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (2:ℝ)^v.d)).mp
  rw [add_mul,div_mul_cancel₀ _ (by positivity)]
  exact m.2

theorem rounded_power (h : v.Setup) (g : v.increment ≤ v.eps) :
    99/100 * (v.share true)^(v.t+1) ≤ v.preferred^(v.t+1) := by
  have hp := h.preferred_half
  have hs := h.preferred_bounds g
  have l : 0 < v.share true := by linarith
  have z : 200*((v.t:ℝ)+1) ≤ 2^v.d := by
    have j := v.basic
    have r := h.ordered
    calc
      _ ≤ (2:ℝ)^v.B*2^8 := by
        rw [mul_comm 200]
        exact mul_le_mul h.count (by norm_num) (by norm_num) (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have a : -2 ≤ v.preferred/v.share true - 1 := by
    linarith [div_nonneg (show 0 ≤ v.preferred by linarith) l.le]
  have d := one_add_mul_le_pow a (v.t+1)
  rw [add_sub_cancel,div_pow] at d
  apply (le_div_iff₀ (pow_pos l _)).mp
  refine le_trans ?_ d
  push_cast
  apply (mul_le_mul_iff_left₀ l).mp
  rw [add_mul,mul_assoc,sub_mul,div_mul_cancel₀ _ l.ne']
  have r := mul_le_mul_of_nonneg_left hs.2 (show 0 ≤ (v.t:ℝ)+1 by positivity)
  have u : ((v.t:ℝ)+1)*(1/2^v.d) ≤ 1/200 := by
    rw [← div_eq_mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  linarith only [u,r,hp,hs.1]

end PolylogExtractors.JointChanges.Plan.Setup

end

/-! ## A fixed pair of maps, independent of the supports and changes -/

section

open Classical Finset
namespace PolylogExtractors.JointChanges

/-- Seed and linear reader chosen before the two sources. -/
structure Scheme (v : Plan) (a : Bool) where
  G : Word v.n → Word v.e
  H : Word v.d → Word v.n → Word (v.m+a.toNat-v.d)

namespace Scheme

variable {v : Plan} {a : Bool}

/-- The parameter, generator and reader guarantees for this choice. -/
structure Sound (r : Scheme v a) : Prop where
  setup : v.Setup
  extra : a = true → v.second
  seed : v.need.joint r.G
  hash : Strong r.H (v.m-3*v.u) v.u

@[expose] def eval (r : Scheme v a) (x : Word v.n) : Word (v.m+a.toNat) :=
  let s := v.parse a (r.G x)
  Plan.pack (p := v) s (r.H s x)

theorem Sound.eval_legal {r : Scheme v a} (h : r.Sound) (x : Word v.n) :
    v.legal a (number (r.eval x)) := by
  have b : v.d ≤ v.m+a.toNat := by have := h.setup.sizes; omega
  exact (h.setup.allowed b _ _).mpr ⟨_,⟨r.G x,rfl⟩,_,rfl⟩

end Scheme

end PolylogExtractors.JointChanges

end

/-! ## The uniform trial with translated reports -/

section

open Classical Finset
namespace PolylogExtractors.Expanded

open JointChanges (Plan)

namespace Experiment

/-- Mean per label and allowed output. -/
@[expose] def lam (q : Experiment) : ℝ := q.base / Nat.card q.Cell

/-- The relative row size. -/
@[expose] def v (q : Experiment) (r : q.Row) := q.N r / q.base

end Experiment

end PolylogExtractors.Expanded

end

/-! ## Uniform cells and all formal lists -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

instance names (q : Experiment) : Nonempty q.Ω := ⟨⟨q.p.parse q.extra 0,0,rfl⟩⟩

theorem cell_pos (q : Experiment) : 0 < (Nat.card q.Cell:ℝ) := by
  rw [Nat.card_eq_fintype_card]
  positivity

theorem label_pos (q : Experiment) : 0 < (Nat.card q.Label:ℝ) := by
  rw [Nat.card_eq_fintype_card]
  positivity

theorem base_pos (q : Experiment) : 0 < q.base :=
  div_pos (by positivity) q.label_pos

theorem lam_pos (q : Experiment) : 0 < q.lam :=
  div_pos q.base_pos q.cell_pos

theorem labels (q : Experiment) :
    Nat.card q.Label = 2^q.p.obs * (Nat.card q.Cell+1)^q.p.t := by
  simp only [Label,Nat.card_eq_fintype_card,Fintype.card_prod,Word,Fintype.card_fun,
    Fintype.card_option,Fintype.card_fin,ZMod.card]

@[expose] def write (q : Experiment) (z : q.Cell) : Word q.l := pack (p := q.p) z.1.val z.2

namespace Basic

theorem code_width (h : q.Basic) : q.p.d ≤ q.l := by
  have := h.scale.sizes
  unfold l
  omega

theorem injective (h : q.Basic) : Function.Injective q.write := by
  rintro ⟨s,a⟩ ⟨t,b⟩ w
  have e : number s.val = number t.val :=
    (low_bits h.code_width _ _).symm.trans
      ((congrArg (fun x => number x % 2^q.p.d) w).trans (low_bits h.code_width _ _))
  have eq : s = t := Subtype.ext (Place.inj e)
  subst t
  have y := congrArg number w
  change number (pack (p := q.p) (l := q.l) s.val a) =
    number (pack (p := q.p) (l := q.l) s.val b) at y
  rw [packed h.code_width,packed h.code_width] at y
  have m : a = b := Place.inj
    (Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel y))
  rw [m]

theorem name_count (h : q.Basic) : Nat.card q.Ω = q.p.slots q.extra := by
  have m : q.p.slots q.extra ≤ 2^q.p.d := by
    cases q.extra
    · exact le_rfl
    exact h.scale.keep_bounds.2
  rw [Nat.card_eq_fintype_card,← card_univ,← card_range (q.p.slots q.extra)]
  refine card_bij (fun z _ => number z.val)
    (fun z _ => mem_range.mpr ((h.scale.mem _ _).mp z.property))
    (fun _ _ _ _ e => Subtype.ext (Place.inj e)) ?_
  intro i u
  have a := mem_range.mp u
  have b := (ListCase.unpack_value q.p.d i).trans (Nat.mod_eq_of_lt (a.trans_le m))
  exact ⟨⟨_,(h.scale.mem _ _).mpr (b.trans_lt a)⟩,mem_univ _,b⟩

theorem cell_count (h : q.Basic) : Nat.card q.Cell = q.p.slots q.extra * 2^(q.l-q.p.d) := by
  rw [Nat.card_prod,h.name_count,Nat.card_eq_fintype_card,TV.card]

end Basic

end PolylogExtractors.Expanded.Experiment

end

/-! ## Uniform names, name probabilities and capacities -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

namespace Basic

theorem alphabet (h : q.Basic) :
    (Nat.card q.Cell:ℝ) = q.p.share q.extra * 2^q.l := by
  have a : (q.p.slots q.extra:ℝ) = q.p.share q.extra * 2^q.p.d := by
    cases q.extra
    · simp [slots,share]
    exact q.p.share_keep
  rw [h.cell_count,Nat.cast_mul,a,mul_assoc,Nat.cast_pow,Nat.cast_ofNat,← pow_add,
    Nat.add_sub_of_le h.code_width]

theorem base_alphabet (h : q.Basic) (e : q.extra = false) :
    (Nat.card q.Cell:ℝ) = 2^q.p.m := by
  rw [h.alphabet,l,e]
  simp [share]

theorem band (h : q.Basic) :
    (2:ℝ)^q.p.m ≤ Nat.card q.Cell ∧ (Nat.card q.Cell:ℝ) ≤ 2^q.l := by
  have a := h.scale.share_bounds q.extra
  rw [h.alphabet]
  refine ⟨?_,mul_le_of_le_one_left (by positivity) a.2⟩
  by_cases f : q.extra = false
  · simp [l,f,share]
  have g : q.extra = true := Bool.eq_true_of_not_eq_false f
  rw [l,pow_add]
  have u := mul_le_mul_of_nonneg_right a.1 (show (0:ℝ) ≤ 2^q.p.m by positivity)
  rw [g] at u ⊢
  simp only [Bool.toNat_true,pow_one]
  linarith only [u,show (0:ℝ) ≤ 2^q.p.m by positivity]

end Basic

/-- Number of hash values allowed at this seed. -/
@[expose] def capacity (q : Experiment) (s : q.p.Code) : ℝ :=
  2^(q.l-q.p.width s)

theorem capacity_pos (q : Experiment) (s : q.p.Code) : 0 < q.capacity s := by
  unfold capacity
  positivity

theorem probability (q : Experiment) (s : q.p.Code) :
    q.prob s = ((univ.filter fun x => q.p.parse q.extra x = s).card:ℝ) / 2^q.p.e := by
  rw [prob,avg,sum_boole,TV.card_real]

theorem prob_nn (q : Experiment) (s : q.p.Code) : 0 ≤ q.prob s := by
  rw [probability]
  positivity

/-- Actual letters of the seed alphabet. -/
@[expose] def pull (q : Experiment) (z : Word q.p.e) : q.Ω :=
  ⟨q.p.parse q.extra z,z,rfl⟩

theorem by_seed (q : Experiment) (f : q.Ω → ℝ) :
    avg (fun z => f (q.pull z)) = ∑ s : q.Ω, q.prob s.val * f s := by
  have u (z : Word q.p.e) :
      f (q.pull z) = ∑ s : q.Ω, (if q.p.parse q.extra z = s.val then 1 else 0) * f s := by
    have a (s : q.Ω) : q.p.parse q.extra z = s.val ↔ q.pull z = s :=
      ⟨fun h => Subtype.ext h, fun e => congrArg Subtype.val e⟩
    simp only [a,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]
  simp only [u,Avg.sum,Avg.mulc,prob]

theorem sum_prob (q : Experiment) : ∑ s : q.Ω, q.prob s.val = 1 := by
  simpa only [mul_one,Avg.const] using (q.by_seed (fun _ => 1)).symm

namespace Basic

theorem cap_scale (h : q.Basic) (s : q.p.Code) :
    q.capacity s * 2^(q.p.width s) = 2^q.l := by
  rw [capacity,← pow_add,Nat.sub_add_cancel (h.code_width)]

theorem cap_ratio (h : q.Basic) (s : q.p.Code) :
    q.capacity s / Nat.card q.Cell = 1 / (q.p.share q.extra * 2^(q.p.width s)) := by
  have t := h.scale.share_bounds q.extra
  have a : 0 < q.p.share q.extra := by linarith
  rw [h.alphabet,div_eq_div_iff (by positivity) (by positivity),mul_left_comm,
    h.cap_scale,one_mul]

theorem base_prob (h : q.Basic) (a : q.extra = false) (s : q.Ω) :
    q.prob s.val = (1+q.p.τ q.extra*mark s.val)/2^q.p.d := by
  rcases s with ⟨s,_⟩
  unfold prob
  simp only [a]
  exact h.scale.ordinary_prob _

end Basic

end PolylogExtractors.Expanded.Experiment

end

/-! ## The density on the allowed alphabet -/

section

open Classical Finset
namespace PolylogExtractors.Expanded.Experiment

open JointChanges.Plan
variable {q : Experiment} {n d m j k s : ℕ}

theorem seeds_le (q : Experiment) : Nat.card q.Ω ≤ 2^q.p.d := by
  rw [Nat.card_eq_fintype_card,← TV.card]
  exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

@[expose] def bias (q : Experiment) (s : q.Ω) := q.p.τ q.extra * mark s.val

theorem bias_le (q : Experiment) (s : q.Ω) : |q.bias s| ≤ 1 := by
  rw [bias,abs_mul,mark_unit,mul_one,τ]
  split
  · rw [abs_of_nonneg (by positivity)]
    exact div_le_self zero_le_one (one_le_pow₀ (by norm_num))
  norm_num

theorem bias_zero (q : Experiment) (a : q.extra = true) (s : q.Ω) : q.bias s = 0 := by
  rw [bias,show q.p.τ q.extra = 0 by simp [τ,a],zero_mul]

namespace Basic

theorem balanced (h : q.Basic) (a : q.extra = false) :
    avg (fun s : q.Ω => mark s.val) = 0 := by
  have g : Function.Surjective (fun s : q.Ω => s.val) := by
    intro x
    have t := (h.scale.mem q.extra x).mpr (by rw [a]; exact Place.number_bound x)
    exact ⟨⟨x,t⟩,rfl⟩
  have n := h.scale.ordered
  exact (Avg.reindex (Equiv.ofBijective _ ⟨Subtype.val_injective,g⟩) mark).trans
    (mark_avg (by omega))

theorem close (h : q.Basic) (s : q.Ω) :
    |q.prob s.val - (1 + q.bias s) * (q.capacity s.val / Nat.card q.Cell)| ≤ 1/2^q.p.e := by
  rw [h.cap_ratio,width]
  by_cases f : q.extra = false
  · rw [h.base_prob f,show q.p.share q.extra = 1 by simp [f,share],one_mul,
      ← div_eq_mul_one_div,bias,sub_self,abs_zero]
    positivity
  have a := Bool.eq_true_of_not_eq_false f
  rw [bias_zero _ a,add_zero,one_mul]
  rcases s with ⟨x,v⟩
  have w := (h.scale.mem _ _).mp v
  rw [a] at w
  simp only [probability,a,h.scale.extra_short,← q.p.share_keep]
  exact ListCase.residue_near w

end Basic

end PolylogExtractors.Expanded.Experiment

end
