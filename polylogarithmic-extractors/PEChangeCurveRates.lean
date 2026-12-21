module

public import PEChangeCurveFresh

public section
noncomputable section

/-! # Fresh-name discrepancy at every fixed row -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

theorem drift_cap (q : Trial) (j : q.Label) (β : q.Reports j) (s : q.Name)
    (y : q.X) (c : Word q.m) : q.drift j β s y c ≤ q.N j β y/q.M :=
  max_le (sub_le_self _ (mul_nonneg (q.prob_range _).1 (Nat.cast_nonneg _)))
    (div_nonneg (q.N_nn _ _ _) q.M_pos.le)

theorem repeated (q : Trial) (x : ℝ) :
    (∑ _ : q.Name, ∑ _ : Word q.m, x/q.M) = x := by
  simp only [sum_const,nsmul_eq_mul,card_univ,Word,Fintype.card_fun,Fintype.card_fin,Name,
    ZMod.card,M,C,Nat.cast_pow,Nat.cast_ofNat]
  have := q.name_pos
  field_simp

variable {d k u : ℕ}

theorem Reader.drift_one (r : q.Reader d k u) (β : q.Reports j) (s : q.Name) (y : q.X)
    (c : Word q.m) :
    q.drift j β s y c ≤ (1/2^u*q.N j β y)/q.M +
      1/q.D*|q.W j β s y c - q.N j β y/q.C| := by
  have a : 0 < (q.D:ℝ) := by exact_mod_cast q.name_pos
  have b : 0 < q.C := by unfold C; positivity
  have m := q.M_pos
  have n := q.N_nn j β y
  have l : (1:ℝ)/2^u ≤ 1 := one_div_le_one_div_of_le
    (by norm_num : (0:ℝ) < 1) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) |>.trans (by norm_num)
  have h := div_nonneg (sub_nonneg.mpr l) a.le
  have g := mul_le_mul_of_nonneg_left (neg_le_abs (q.W j β s y c-q.N j β y/q.C)) h
  have i := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (sub_le_self (1:ℝ) (by positivity : (0:ℝ) ≤ 1/2^u)) a.le)
    (abs_nonneg (q.W j β s y c-q.N j β y/q.C))
  have e : q.N j β y/q.M = (1/2^u*q.N j β y)/q.M +
      (1-1/2^u)/q.D*(q.N j β y/q.C) := by
    rw [M]
    field_simp
    ring
  have t := mul_le_mul_of_nonneg_right (r.lower s)
    (show 0 ≤ q.W j β s y c from Nat.cast_nonneg _)
  exact max_le (by linarith only [e,t,g,i]) (by positivity)

theorem Reader.drift_all (r : q.Reader d k u) (a : Function.Injective q.l)
    (β : q.Reports j) (y : q.X) :
    (∑ s, ∑ c, q.drift j β s y c) ≤
      (1+2*q.E)*(1/2^u)*q.N j β y + 2^k := by
  rcases le_total ((2:ℝ)^k) (q.N j β y) with l|l
  · have m := sum_le_sum (s:=univ) fun s _ => sum_le_sum (s:=univ)
      fun c _ => r.drift_one β s y c
    simp only [sum_add_distrib] at m
    rw [repeated] at m
    have t := r.active a β y l
    simp only [mul_sum] at t
    linarith only [m,t,show 0 ≤ (2:ℝ)^k by positivity]
  have p := q.N_nn j β y
  have o : 0 < q.E := by unfold E; positivity
  exact (sum_le_sum fun s _ => sum_le_sum fun c _ => q.drift_cap j β s y c).trans
    ((q.repeated _).le.trans (l.trans (le_add_of_nonneg_left (by positivity))))

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## All contributions of a fixed name and a fixed reported row -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

@[expose] def rent (q : Trial) (w : ℕ) (a ε : ℝ) :=
  q.E*(a+q.colorFee w) + q.centerFee ε

theorem base_nn (q : Trial) :
    0 ≤ q.K ∧ 0 ≤ q.E ∧ 0 ≤ q.C := by
      unfold K E C; exact ⟨by positivity,by positivity,by positivity⟩

theorem load_nn (q : Trial) (j : q.Label) (s : q.Name) : 0 ≤ q.load j s :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp

theorem rent_nn (q : Trial) (w : ℕ) {a ε : ℝ} (x : 0 ≤ a) (y : 0 < ε) :
    0 ≤ q.rent w a ε := by
  have r := Chart.factor_pos (2*q.t+1)
  have m := q.T.pos
  have n := q.S.pos
  unfold rent colorFee centerFee E Chart.error
  positivity

variable {θ a b ε : ℝ}

theorem Valid.byName (g : q.Valid w h v) (s : q.Name) (β : q.Reports j)
    (lo : 0 ≤ θ) (hi : θ ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (u : 0 < ε)
    (line : ∀ r, 0 ≤ r → deficit θ r ≤ a + b*r) :
    (∑ y, ∑ c, ∑ z, q.ordinary θ j β s y c z) ≤
      b*q.solid j β s + ε*(q.t+1:ℝ)*q.expense j β s + (∑ y, ∑ c, q.drift j β s y c) +
      (if q.clear j s then 0 else q.paid j β/q.D) +
      (q.volume j s*q.rent w a ε + q.load j s*(q.E*a/w)) := by
  by_cases l : q.clear j s
  · rw [ite_eq_left l,rent]
    have m := g.all_colors l β θ a b line ha
    have d := q.raised_total j β s lo hi
    have c : q.discrepancy j β s ≤ ε*(q.t+1:ℝ)*q.expense j β s + q.volume j s*q.centerFee ε :=
      g.center u j β s
    linarith only [m,d,c]
  rw [ite_eq_right l]
  apply (q.unavoidable j β s hi).trans
  apply le_add_of_le_of_nonneg (le_add_of_nonneg_left _)
  · have x := q.rent_nn w ha u
    have y := q.load_nn j s
    obtain ⟨k,e,_⟩ := q.base_nn
    unfold volume
    positivity
  exact add_nonneg (add_nonneg (mul_nonneg hb (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => Nat.cast_nonneg _)) (mul_nonneg (by positivity)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> simp))) (sum_nonneg fun _ _ =>
        sum_nonneg fun _ _ => le_max_right _ _)

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## Summing independently over the reported colors -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

@[expose] def countPrice (q : Trial) (u : ℕ) (b : ℝ) :=
  b + ((1+2*q.E)*(1/2^u)+(q.t:ℝ)/q.D)

@[expose] def blockPrice (q : Trial) (w k : ℕ) (a ε : ℝ) (j : q.Label) :=
  q.K * 2^k + ∑ s, (q.volume j s*q.rent w a ε + q.load j s*(q.E*a/w))

@[expose] def due (q : Trial) (θ : ℝ) (j : q.Label) (β : q.Reports j) :=
  ∑ s, ∑ y, ∑ c, ∑ z, q.ordinary θ j β s y c z

theorem all_solid (q : Trial) (j : q.Label) (β : q.Reports j) :
    ∑ s, q.solid j β s = q.paid j β := by
  unfold solid
  rw [sum_comm]
  exact sum_congr rfl fun y _ => q.Z_sum j β y

variable {θ a b ε : ℝ} {d k u : ℕ}

theorem Valid.row_price (g : q.Valid w h v) (r : q.Reader d k u)
    (j : q.Label) (β : q.Reports j)
    (lo : 0 ≤ θ) (hi : θ ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (e : 0 < ε)
    (line : ∀ z, 0 ≤ z → deficit θ z ≤ a + b*z) :
    q.due θ j β ≤
      q.countPrice u b * q.paid j β + ε*(q.t+1:ℝ)*(∑ s, q.expense j β s) +
        q.blockPrice w k a ε j := by
  have m := sum_le_sum (s:=univ) fun s _ => g.byName s β lo hi ha hb e line
  have t := sum_le_sum (s:=univ) fun y _ => r.drift_all g.left β y
  rw [sum_comm,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,card_univ] at t
  have f := q.blocked_total j β
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,all_solid] at m
  refine m.trans ?_
  unfold countPrice blockPrice K
  unfold Trial.paid at f ⊢
  linarith only [f,t]

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## A single allowance for all reported color patterns -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

theorem volume_lb (q : Trial) (j : q.Label) :
    q.M*q.K ≤ ∑ s, q.volume j s := by
  rw [M]
  have t (s : q.Name) : q.C*q.K ≤ q.volume j s := by
    apply mul_le_mul_of_nonneg_right _ q.base_nn.1
    have l := Nat.cast_le (α:=ℝ) |>.mpr (card_bounds (q.candidates j) (q.hash s) q.R).1
    simpa only [C,Word,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,Nat.cast_ofNat]
      using l
  have g := sum_le_sum (s:=univ) fun s _ => t s
  simp only [sum_const,nsmul_eq_mul,card_univ,Name,Fintype.card_fin,← mul_assoc] at g
  exact g

theorem volume_sum (q : Trial) : ∑ j, ∑ s, q.volume j s = q.area*q.K := by
  simp only [volume,area,Nat.cast_sum,← sum_mul]

theorem reports_size (q : Trial) (j : q.Label) :
    (Fintype.card (q.Reports j):ℝ) ≤ q.E^q.t := by
  simp only [Reports,Word,E,Fintype.card_fun,Fintype.card_fin,ZMod.card,
    Nat.cast_pow,Nat.cast_ofNat]
  exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (q.sites j)

theorem block_sum (q : Trial) (w k : ℕ) {a ε δ : ℝ} (ha : 0 ≤ a) (u : 0 < ε)
    (m : (2:ℝ)^k ≤ δ*q.M) :
    (∑ j, ∑ _ : q.Reports j, q.blockPrice w k a ε j) ≤
      q.E^q.t*(q.area*q.K*(δ+q.rent w a ε) + (q.K*q.K)*(q.E*a/w)) := by
  have r := q.base_nn
  have c := q.rent_nn w ha u
  have t (j : q.Label) : 0 ≤ q.blockPrice w k a ε j := by
    refine add_nonneg (mul_nonneg r.1 (by positivity)) (sum_nonneg fun s _ => add_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) r.1) c)
      (mul_nonneg (q.load_nn _ _) (div_nonneg (mul_nonneg r.2.1 ha) (Nat.cast_nonneg _))))
  have p (j : q.Label) : q.K*2^k ≤ (∑ s, q.volume j s)*δ := by
    have d := nonneg_of_mul_nonneg_left ((by positivity : (0:ℝ) ≤ 2^k).trans m) q.M_pos
    exact (mul_le_mul_of_nonneg_left m r.1).trans (by
      rw [show q.K*(δ*q.M) = q.M*q.K*δ by ring]
      exact mul_le_mul_of_nonneg_right (q.volume_lb j) d)
  simp only [sum_const,nsmul_eq_mul,card_univ]
  apply (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (q.reports_size j) (t j)).trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg r.2.1 _)
  unfold blockPrice
  apply (sum_le_sum fun j _ => add_le_add (p j) le_rfl).trans
  simp only [sum_add_distrib,← sum_mul,volume_sum,load,used_sum]
  unfold K
  exact le_of_eq (by ring)

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## The raw upper estimate before the embedding of the colors -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Trial

open Hybrid Blocks
variable {q : Trial}
variable {j : q.Label} {s : q.Name} {w h v : ℕ}

@[expose] def estimate (q : Trial) (w u : ℕ) (a b ε δ : ℝ) :=
  q.countPrice u b + ε*(q.t+1:ℝ)*2 +
    q.E^q.t*(q.area/q.K*(δ+q.rent w a ε)+q.E*a/w)

theorem K_pos (q : Trial) : 0 < q.K := by unfold K; exact_mod_cast Fintype.card_pos
theorem E_pos (q : Trial) : 0 < q.E := by unfold E; positivity

@[expose] def bill (q : Trial) (θ : ℝ) :=
  ∑ j, ∑ β, q.due θ j β

variable {θ a b ε δ : ℝ} {d k u : ℕ}

theorem Valid.estimate (g : q.Valid w h v) (r : q.Reader d k u)
    (lo : 0 ≤ θ) (hi : θ ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (e : 0 < ε)
    (line : ∀ z, 0 ≤ z → deficit θ z ≤ a + b*z) (m : (2:ℝ)^k ≤ δ*q.M) :
    q.bill θ ≤ q.K*q.K*q.estimate w u a b ε δ := by
  have t := sum_le_sum (s:=univ) fun j _ => sum_le_sum (s:=univ)
    fun β _ => g.row_price r j β lo hi ha hb e line
  simp only [sum_add_distrib,← mul_sum,Trial.paid,row_sum] at t
  apply t.trans
  have p : (∑ j, ∑ β, ∑ s, q.expense j β s) ≤ q.K*(q.K*2) := q.expenses
  apply (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left p (by positivity)))
    (q.block_sum w k ha e m)).trans
  change q.countPrice u b*(q.K*q.K) + _ + _ ≤ _
  have l := q.K_pos
  unfold Trial.estimate
  apply le_of_eq
  field_simp

end PolylogExtractors.ChangeCurve.Trial

end

/-! ## Multiplying the slot bound by the price per cell -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Bill

variable {E x a b t δ A Z c γ α : ℝ}

theorem square (u : 1 ≤ x) (h : x^2 ≤ E) : x ≤ E :=
  (le_self_pow₀ u (by decide : (2:ℕ)≠0)).trans h

theorem product (u : 1 ≤ x) (h : x^2 ≤ E) (l : 0 ≤ a)
    (g : a ≤ 2*E^2) (v : 0 ≤ α) (j : 0 ≤ c) (m : c ≤ γ)
    (s : a*c ≤ 2+γ) (r : A ≤ (1+α/E)*c+1/E^4) :
    A*(a+4/x) ≤ a*c + (α*(2+γ)+4*(1+α)*γ+6)/x := by
  have b := square u h
  have d := u.trans b
  have p : 0 < x := by linarith
  have e : 0 < E := p.trans_le b
  have z : 0 ≤ γ := j.trans m
  have f : (α/E)*(a*c) ≤ α*(2+γ)/x := by
    rw [div_mul_eq_mul_div]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left s v) p b
  have i : (1+α/E)*c*(4/x) ≤ 4*(1+α)*γ/x := by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ p.le
    have o : (1+α/E)*c ≤ (1+α)*γ :=
      mul_le_mul (add_le_add le_rfl (div_le_self v d)) m j (by positivity)
    linarith only [o]
  have y : a+4/x ≤ 6*E^2 := by
    linarith only [g,div_le_self (by norm_num : (0:ℝ) ≤ 4) u,
      one_le_pow₀ (n:=2) d]
  have k : (1/E^4)*(a+4/x) ≤ 6/x := by
    rw [one_div,inv_mul_le_iff₀ (by positivity),← mul_div_assoc,le_div_iff₀ p]
    have w := mul_le_mul_of_nonneg_left (b.trans (le_self_pow₀ d (by decide : (2:ℕ) ≠ 0)))
      (by positivity : 0 ≤ 6*E^2)
    linarith only [mul_le_mul_of_nonneg_right y p.le,w]
  refine (mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ a + 4/x)).trans ?_
  simp only [div_eq_mul_inv] at f i k ⊢
  linarith only [f,i,k]

end PolylogExtractors.ChangeCurve.Bill

end

/-! ## Prices of truncated reads, defective slots and finite color samples -/

section

open Classical Finset
namespace PolylogExtractors.ChangeCurve.Bill

variable {E x a b t δ A Z c γ α : ℝ}

theorem local_price (u : 1 ≤ x) (h : x^2 ≤ E)
    (d : δ ≤ 1) (r : b ≤ 1/E) (s : Z ≤ 1) :
    δ+(E*(a+b) + (1/(1/x)+1/x*Z)) ≤ E*(a+4/x) := by
  have p : 0 < x := by linarith
  have v : 0 < E := p.trans_le (square u h)
  have i : 1/x*Z ≤ 1 :=
    (mul_le_of_le_one_right (by positivity) s).trans (div_le_self zero_le_one u)
  have z := (mul_le_mul_of_nonneg_left r v.le).trans_eq (mul_one_div_cancel v.ne')
  rw [one_div,one_div,inv_inv]
  have f : x ≤ E*(1/x) := by rw [← mul_div_assoc,le_div_iff₀ p]; nlinarith only [h]
  simp only [div_eq_mul_inv] at i f ⊢
  linarith only [d,i,z,u,f]

theorem report_price (u : 1 ≤ x) (h : x^2 ≤ E)
    (s : E^2 ≤ Z) (v : Z ≤ A) (n : 0 ≤ t) :
    (1+2*E)*(1/Z)+t/A ≤ (3+t)/x := by
  have m := square u h
  have p : 0 < x := by linarith
  have e : 0 < E := p.trans_le m
  have a : E ≤ Z := (le_self_pow₀ (u.trans m) (by decide : (2:ℕ)≠0)).trans s
  rw [add_div,mul_one_div]
  refine add_le_add ?_ (div_le_div_of_nonneg_left n p (m.trans (a.trans v)))
  rw [div_le_div_iff₀ (e.trans_le a) p]
  have j := mul_le_mul_of_nonneg_left m (by positivity : 0 ≤ 1+2*E)
  have k := le_self_pow₀ (u.trans m) (by decide : (2:ℕ)≠0)
  linarith only [s,j,k]

theorem trunc_price (t : ℕ) (u : 1 ≤ x) (h : x^2 ≤ E) (g : a ≤ 2*E^2) :
    E^t*(E*a/E^(4*(t+1))) ≤ 2/x := by
  have b := square u h
  have d := u.trans b
  have p : 0 < x := by linarith
  have e : 0 < E := p.trans_le b
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) p]
  have c := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ E^(t+1)*x)
  have i := mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*E^(t+1)*E^2)
  have s := pow_le_pow_right₀ d (show t+1+2+1 ≤ 4*(t+1) by omega)
  rw [pow_add,pow_add,pow_succ,pow_one] at s
  rw [pow_succ] at c i
  linarith only [c,i,s]

end PolylogExtractors.ChangeCurve.Bill

end
