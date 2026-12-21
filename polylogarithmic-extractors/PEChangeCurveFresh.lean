module

public import PEChangeCurveActive

public section
noncomputable section

/-! # Summing a color shortfall without disclosing the block -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

variable (p : q.Slots j s) (β : q.Reports j)

theorem count_at (y : q.X) (c : Word q.m) :
    q.Z j β s y c = ∑ b : q.Bucket j s,
      if b.1 = c then (q.family j s p β).count b y else 0 := by
  have g := first_sum p β y c (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one] at g
  refine g.trans (sum_congr rfl fun b _ => ?_)
  by_cases e : b.1 = c
  · simp only [e,ite_true,Color.Batch.count,Color.number]
    refine sum_congr rfl fun i _ => ?_
    have t : (q.family j s p β).reports b y i ↔ q.tones j (p.slot i b) y = β := Iff.rfl
    by_cases u : q.tones j (p.slot i b) y = β <;> simp [hit,t,u]
  simp [e]

theorem total_at (y : q.X) :
    (∑ b, (q.family j s p β).count b y) = ∑ c, q.Z j β s y c := by
  simp_rw [count_at p]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single_of_mem b.1 (mem_univ _)]
  · simp
  exact fun _ _ t => ite_eq_right t.symm

theorem deficit_at (θ : ℝ) (y : q.X) (z : Word q.e) :
    (∑ c, pos (θ*(q.Z j β s y c * Color.atom q.e) - q.Z' j β s y c z)) ≤
      ∑ b, (q.family j s p β).margin θ z b y := by
  unfold Color.Batch.margin
  apply collapse_pos
  intro c
  have g := first_sum p β y c (fun x => if q.T.G (q.source x y) = z then 1 else 0)
  rw [count_at p,Z',← sum_boole,g,sum_mul,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases e : b.1 = c
  · simp only [e,ite_true]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    have t : (q.family j s p β).reports b y i ↔ q.tones j (p.slot i b) y = β := Iff.rfl
    have a : (q.family j s p β).colors b y i = q.T.G (q.source (p.slot i b) y) := rfl
    by_cases u : q.tones j (p.slot i b) y = β <;> simp [hit,t,a,u]
  simp [e]

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## An explicit allowance per subcell for the second seed -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

@[expose] def K (q : Trial) := (Fintype.card q.X:ℝ)
@[expose] def E (q : Trial) := (2:ℝ)^q.e
@[expose] def C (q : Trial) := (2:ℝ)^q.m
@[expose] def M (q : Trial) := (q.D:ℝ)*q.C
@[expose] def volume (q : Trial) (j : q.Label) (s : q.Name) :=
  (Fintype.card (q.Bucket j s):ℝ) * q.K
@[expose] def load (q : Trial) (j : q.Label) (s : q.Name) := ∑ y, q.used j s y
@[expose] def colorFee (q : Trial) (w : ℕ) :=
  (q.R+1:ℝ)^(w+1)*((w:ℝ)*(2*q.T.ε))
@[expose] def solid (q : Trial) (j : q.Label) (β : q.Reports j) (s : q.Name) :=
  ∑ y, ∑ c, q.Z j β s y c

theorem weight_sum (p : q.Slots j s) (β : q.Reports j) (w : ℕ) :
    box univ univ ((q.family j s p β).weight w) =
      q.volume j s + q.load j s / w := by
  unfold box volume K load
  rw [sum_comm]
  have a (y : q.X) : (∑ b, (q.family j s p β).weight w b y) =
      (Fintype.card (q.Bucket j s):ℝ) + q.used j s y/w := by
    change (∑ b, (1 + ((q.active j s p b y).card:ℝ)/w)) = _
    rw [sum_add_distrib,← sum_div,used_eq,sum_const,card_univ,nsmul_eq_mul,mul_one]
  simp_rw [a]
  rw [sum_add_distrib,← sum_div,sum_const,card_univ,nsmul_eq_mul,mul_comm]

theorem solid_sum (p : q.Slots j s) (β : q.Reports j) :
    box univ univ ((q.family j s p β).count) = q.solid j β s := by
  rw [box,sum_comm]
  exact sum_congr rfl fun y _ => total_at p β y

theorem price_sum (p : q.Slots j s) (β : q.Reports j) (w : ℕ) (a b : ℝ) :
    box univ univ (fun x y => (q.family j s p β).weight w x y*a +
      b*((q.family j s p β).count x y * Color.atom q.e)) =
      (q.volume j s + q.load j s / w)*a + b*(q.solid j β s * Color.atom q.e) := by
  rw [← weight_sum p β w,← solid_sum p β]
  simp only [box,sum_add_distrib,← sum_mul,← mul_sum]

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## A bound for all honest colors conditional on a report list -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

@[expose] def shortfall (q : Trial) (θ : ℝ) (j : q.Label) (β : q.Reports j)
    (s : q.Name) (y : q.X) (c : Word q.m) (z : Word q.e) :=
  pos (θ*(q.Z j β s y c * Color.atom q.e) - q.Z' j β s y c z)

theorem Valid.per_color (g : q.Valid w h v) (u : q.clear j s)
    (β : q.Reports j) (θ a b : ℝ) (z : Word q.e)
    (support : ∀ r, 0 ≤ r → deficit θ r ≤ a + b*r) (ha : 0 ≤ a) :
    (∑ y, ∑ c, q.shortfall θ j β s y c z) ≤
      (q.volume j s + q.load j s / w)*a + b*(q.solid j β s * Color.atom q.e)
      + q.volume j s*q.colorFee w := by
  obtain ⟨p⟩ := g.packed j s
  have : Nonempty (q.Bucket j s) := Fintype.card_pos_iff.mp ((by positivity :
    0 < 2^(Chart.space (2*q.t+1) q.S q.T)).trans_le (g.enough j s))
  have r := (g.family u p β).total θ a b z support g.group ha
  rw [price_sum,card_univ,card_univ,Fintype.card_fin,box,sum_comm] at r
  refine (sum_le_sum fun y _ => deficit_at p β θ y z).trans (r.trans_eq ?_)
  unfold colorFee volume K
  ring

theorem Valid.all_colors (g : q.Valid w h v) (u : q.clear j s)
    (β : q.Reports j) (θ a b : ℝ)
    (support : ∀ r, 0 ≤ r → deficit θ r ≤ a + b*r) (ha : 0 ≤ a) :
    (∑ y, ∑ c, ∑ z, q.shortfall θ j β s y c z) ≤
      b*q.solid j β s + q.volume j s*(q.E*(a+q.colorFee w)) + q.load j s*(q.E*a/w) := by
  have r := sum_le_sum (s:=univ) fun z _ => g.per_color u β θ a b z support ha
  rw [sum_const,nsmul_eq_mul,card_univ] at r
  simp_rw [sum_comm (t:=(univ : Finset (Word q.e)))]
  refine r.trans_eq ?_
  simp only [E,Color.atom,Word,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,
    Nat.cast_ofNat]
  have m : (2:ℝ)^q.e ≠ 0 := by positivity
  have n : (w:ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast g.group)
  field_simp
  ring

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## The total cost of the centered first-name comparison -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

/-- Young's inequality with a free parameter lets the cells be added separately. -/
theorem price_abs (x : ℝ) {ε : ℝ} (u : 0 < ε) :
    |x| ≤ 1/ε + ε*x^2 := by
  have b := sq_nonneg (ε*|x|-1)
  rw [sub_sq,mul_pow,sq_abs] at b
  field_simp
  nlinarith only [b,mul_nonneg u.le (abs_nonneg x)]

@[expose] def centerFee (q : Trial) (ε : ℝ) :=
  1/ε + ε*((q.R:ℝ)^2*(2*Chart.error (2*q.t+1) q.S))

@[expose] def discrepancy (q : Trial) (j : q.Label) (β : q.Reports j) (s : q.Name) :=
  ∑ y, ∑ c, |q.Z j β s y c - q.prob s * q.W j β s y c|

theorem Valid.center (a : q.Valid w h v) {ε : ℝ} (u : 0 < ε)
    (j : q.Label) (β : q.Reports j) (s : q.Name) :
    q.discrepancy j β s ≤
      ε*(q.t+1:ℝ)*q.expense j β s +
      Fintype.card (q.Bucket j s)*Fintype.card q.X*q.centerFee ε := by
  obtain ⟨p⟩ := a.packed j s
  apply (sum_le_sum fun y _ => center_size p β y).trans
  rw [sum_comm]
  apply (sum_le_sum fun b _ => sum_le_sum fun y _ => price_abs
    (∑ i, term p i β b y) u).trans
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (a.squares p β) u.le)).trans
  unfold centerFee
  exact le_of_eq (by ring)

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## Reversing the proportional threshold and accounting for coincident names -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

theorem name_pos (q : Trial) : 0 < q.D := Nat.zero_lt_of_lt (q.parse 0).isLt
theorem M_pos (q : Trial) : 0 < q.M := by
  have := q.name_pos
  unfold M C
  positivity
theorem N_nn (q : Trial) (j : q.Label) (β : q.Reports j) (y : q.X) :
    0 ≤ q.N j β y := Nat.cast_nonneg _

@[expose] def ordinary (q : Trial) (θ : ℝ) (j : q.Label) (β : q.Reports j)
    (s : q.Name) (y : q.X) (c : Word q.m) (z : Word q.e) :=
  pos (θ*(q.N j β y/q.M * Color.atom q.e) - q.Z' j β s y c z)

@[expose] def drift (q : Trial) (j : q.Label) (β : q.Reports j) (s : q.Name)
    (y : q.X) (c : Word q.m) :=
  pos (q.N j β y/q.M - q.prob s*q.W j β s y c)

theorem raised {θ X W Z A T : ℝ} (p : 0 ≤ θ) (h : θ ≤ 1) (t : 0 ≤ T) :
    pos (θ*(X*T)-A) ≤ pos (θ*(Z*T)-A) + (pos (X-W)+|Z-W|)*T := by
  have m : θ*(X-Z) ≤ pos (X-W)+|Z-W| := by
    have d : X-Z ≤ pos (X-W)+|Z-W| := by
      linarith only [neg_le_abs (Z-W),show X-W ≤ pos (X-W) from le_max_left _ _]
    exact (mul_le_mul_of_nonneg_left d p).trans
      (mul_le_of_le_one_left (add_nonneg (le_max_right _ _) (abs_nonneg _)) h)
  refine max_le ?_ (add_nonneg (le_max_right _ _)
    (mul_nonneg (add_nonneg (le_max_right _ _) (abs_nonneg _)) t))
  linarith only [mul_le_mul_of_nonneg_right m t,
    show θ*(Z*T)-A ≤ pos (θ*(Z*T)-A) from le_max_left _ _]

theorem colors_total (q : Trial) (u : ℝ) :
    (∑ _ : Word q.e, u*Color.atom q.e) = u := by
  simp only [Color.atom,sum_const,nsmul_eq_mul,card_univ,Word,Fintype.card_fun,Fintype.card_fin,
    ZMod.card,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem raised_total (q : Trial) (j : q.Label) (β : q.Reports j) (s : q.Name)
    {θ : ℝ} (p : 0 ≤ θ) (h : θ ≤ 1) :
    (∑ y, ∑ c, ∑ z, q.ordinary θ j β s y c z) ≤
      (∑ y, ∑ c, ∑ z, q.shortfall θ j β s y c z) +
      ((∑ y, ∑ c, q.drift j β s y c) + q.discrepancy j β s) := by
  simp only [discrepancy,← sum_add_distrib]
  refine sum_le_sum fun y _ => sum_le_sum fun c _ => ?_
  rw [← q.colors_total (q.drift _ _ _ _ _ + _),← sum_add_distrib]
  exact sum_le_sum fun z _ => raised p h (Color.atom_pos _).le

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## Only the listed names can prevent a color comparison -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

@[expose] def paid (q : Trial) (j : q.Label) (β : q.Reports j) := ∑ y, q.N j β y
@[expose] def blocked (q : Trial) (j : q.Label) := univ.filter fun s => ¬q.clear j s

theorem blocked_count (q : Trial) (j : q.Label) : (q.blocked j).card ≤ q.t := by
  let f : q.Sites j → q.Name := fun i => (q.entry j i).1
  have a : q.blocked j ⊆ univ.image f := by
    intro r u
    obtain ⟨i,h⟩ := not_forall.mp (mem_filter.mp u).2
    exact mem_image.mpr ⟨i,mem_univ _,(not_not.mp h).symm⟩
  exact (card_le_card a).trans (card_image_le.trans (card_univ.le.trans (q.sites j)))

theorem paid_nn (q : Trial) (j : q.Label) (β : q.Reports j) :
    0 ≤ q.paid j β := sum_nonneg fun y _ => q.N_nn j β y

theorem unavoidable (q : Trial) (j : q.Label) (β : q.Reports j) (s : q.Name)
    {θ : ℝ} (h : θ ≤ 1) :
    (∑ y, ∑ c, ∑ z, q.ordinary θ j β s y c z) ≤ q.paid j β/q.D := by
  rw [paid,sum_div]
  refine sum_le_sum fun y _ => ?_
  have t := div_nonneg (q.N_nn j β y) q.M_pos.le
  have l (c : Word q.m) (z : Word q.e) :
      q.ordinary θ j β s y c z ≤ (q.N j β y/q.M)*Color.atom q.e := by
    have u := mul_nonneg t (Color.atom_pos q.e).le
    exact max_le ((sub_le_self _ (show 0 ≤ q.Z' j β s y c z from Nat.cast_nonneg _)).trans
      (mul_le_of_le_one_left u h)) u
  refine (sum_le_sum fun c _ => sum_le_sum fun z _ => l c z).trans_eq ?_
  simp only [Color.atom,sum_const,nsmul_eq_mul,card_univ,Word,Fintype.card_fun,Fintype.card_fin,
    ZMod.card,M,C,Nat.cast_pow,Nat.cast_ofNat]
  have := q.name_pos
  field_simp

theorem blocked_total (q : Trial) (j : q.Label) (β : q.Reports j) :
    (∑ s, if q.clear j s then 0 else q.paid j β/q.D) ≤
      (q.t:ℝ)/q.D*q.paid j β := by
  have e : (∑ s, if q.clear j s then 0 else q.paid j β/q.D) =
      ∑ _ ∈ q.blocked j, q.paid j β/q.D := by
    rw [blocked,sum_filter]
    exact sum_congr rfl fun s _ => by by_cases u : q.clear j s <;> simp [u]
  rw [e,sum_const,nsmul_eq_mul,div_mul_eq_mul_div,mul_div_assoc (q.t:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast q.blocked_count j)
    (div_nonneg (q.paid_nn _ _) (Nat.cast_nonneg _))

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## A linear read on the selected first-name alphabet -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

open PolylogExtractors.Experiment (deviation deviation_nn full_deviation)

structure Reader (q : Trial) (d k u : ℕ) : Prop where
  family : ∃ (H : Word d → Word q.n → Word q.m) (f : q.Name → Word d),
    Strong H k u ∧ Function.Injective f ∧ ∀ s, H (f s) = q.H s
  size : (2:ℝ)^d ≤ q.E*q.D
  lower : ∀ s : q.Name, (1-1/(2:ℝ)^u)/q.D ≤ q.prob s

variable {d k u : ℕ}

theorem Reader.restricted (r : q.Reader d k u) (a : Function.Injective q.l)
    (p : q.X → ℝ) (b : ∀ x, 0 ≤ p x ∧ p x ≤ 1) (l : (2:ℝ)^k ≤ ∑ x, p x) :
    (∑ s, (1/q.D:ℝ) * deviation p (q.hash s)) ≤ q.E*(2*(1/(2:ℝ)^u)*(∑ x, p x)) := by
  obtain ⟨H,f,h,i,e⟩ := r.family
  have c := q.name_pos
  have t : (1/q.D:ℝ) ≤ q.E*(1/2^d) := by
    rw [mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact r.size
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (full_deviation q.l a h b l)
    (by unfold E; positivity))
  rw [mul_sum]
  refine sum_le_sum_of_injOn f i.injOn (subset_univ _) (fun s _ => ?_) (fun s _ _ => ?_)
  · rw [e,← mul_assoc]
    exact mul_le_mul_of_nonneg_right t (deviation_nn _ _)
  exact mul_nonneg (by unfold E; positivity) (mul_nonneg (by positivity) (deviation_nn _ _))

theorem Reader.active (r : q.Reader d k u) (a : Function.Injective q.l)
    (β : q.Reports j) (y : q.X) (l : (2:ℝ)^k ≤ q.N j β y) :
    (∑ s, (1/q.D:ℝ) * ∑ c, |q.W j β s y c - q.N j β y/q.C|) ≤
      q.E*(2*(1/(2:ℝ)^u)*q.N j β y) := by
  let p := fun x => if x ∈ q.population j β y then (1:ℝ) else 0
  have b (x) : 0 ≤ p x ∧ p x ≤ 1 := by unfold p; split <;> simp
  have t : (∑ x, p x) = q.N j β y := by simp [p,N]
  have g := r.restricted a p b (l.trans_eq t.symm)
  rw [t] at g
  refine le_trans ?_ g
  refine sum_le_sum fun s _ => le_of_eq ?_
  rw [deviation,t]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  have e : marginalLaw p (q.hash s) c = q.W j β s y c := by
    rw [marginalLaw,W,pool,← sum_boole]
    conv_rhs => rw [← univ_inter (q.population j β y),← filter_mem_eq_inter,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases d : x ∈ q.population j β y <;> by_cases f : q.hash s x = c <;> simp [p,d,f]
  rw [e]
  rfl

end PolylogExtractors.ChangeCurve.Trial

end
