module

public import PESharpReserves

public section
noncomputable section

/-! # Sampling and population errors on the natural square root scale -/

section

open Classical Finset

namespace PolylogExtractors.JointCells
open Real Highest
variable {A C B n k ρ t s : ℕ} {m : Mode} {p : CellCase}

theorem population_gap (p : CellCase) (m : Mode) :
    0 ≤ psi (2^p.u) (load p) - Profile p m ∧
      psi (2^p.u) (load p) - Profile p m ≤
        1/((2:ℝ)^(p.toContext.lack m)*√(load p)) := by
  have h : ((2:ℝ)^(p.toContext.lack m))*load p = (volume p m:ℝ) := by
    unfold load volume
    push_cast
    rw [pow_add]
  refine Bin.gap (by positivity) (load_one p) ?_ h.le le_rfl
  rw [← h]
  push_cast
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two
    (show p.u ≤ p.toContext.lack m from Nat.le_add_left _ _)) (zero_le_one.trans (load_one p))

theorem scaled (h : p.H+p.u+p.r ≤ p.small) (m : Mode) :
    correction p m * √(load p) ≤ 26/(2:ℝ)^p.H := by
  have a := normalized_term (p:=p) (a:=p.u) (h.trans (min_le_left _ _))
  have b : load p * (if m = .pair then 1/(2:ℝ)^p.k₂ else 0) ≤ 1/(2:ℝ)^p.H := by
    split
    · have t : p.H+p.u+p.r ≤ p.k₂ := h.trans (min_le_right _ _)
      simpa using normalized_term (p:=p) (H:=p.H) (b:=p.k₂) (a:=0) (by omega)
    rw [mul_zero];positivity
  unfold correction
  rw [mul_right_comm, mul_assoc 13, mul_self_sqrt (zero_le_one.trans (load_one p))]
  rw [mul_assoc,mul_add]
  exact (mul_le_mul_of_nonneg_left (add_le_add a b) (by norm_num : (0:ℝ) ≤ 13)).trans_eq
    (by ring)

end PolylogExtractors.JointCells

end

/-! ## A uniform rate of approach to the Poisson profile -/

section

open Classical Finset

namespace PolylogExtractors.JointCells
open Real Highest
variable {A C B n k ρ t s : ℕ} {m : Mode} {p : CellCase}

theorem convergence {W : ℕ} (hh : W ≤ p.H) (hq : W ≤ p.toContext.lack m)
    (hw : 1 ≤ W) (hr : p.H+p.u+p.r ≤ p.small) (b : Bracket p m) :
    |bestError p m - psi (2^p.u) (load p)| * √(load p) ≤ 2400003 / W := by
  have hx : 0 < √(load p) := sqrt_pos.mpr (zero_lt_one.trans_le (load_one p))
  have hW : (0:ℝ) < W := by positivity
  have wc (j : ℕ) (h : W ≤ j) : (W:ℝ) ≤ 2^j := by
    exact_mod_cast (h.trans (Nat.lt_two_pow_self (n:=j)).le)
  obtain ⟨g,h⟩ := population_gap p m
  rw [← abs_of_pos hx,← abs_mul,abs_le]
  constructor
  · have u := (mul_le_mul_of_nonneg_right h hx.le).trans
      (show 1 / ((2:ℝ)^(p.toContext.lack m)*√(load p)) * √(load p) ≤ 1/W by
        rw [← div_div,div_mul_cancel₀ _ hx.ne']
        exact one_div_le_one_div_of_le hW (wc _ hq))
    have v := (scaled hr m).trans (div_le_div_of_nonneg_left (by norm_num) hW (wc _ hh))
    have w := mul_le_mul_of_nonneg_right b.1 hx.le
    have f : (0:ℝ) ≤ 1/W := by positivity
    simp only [div_eq_mul_inv] at u v w f ⊢
    linarith only [u,v,w,f]
  have r : bestError p m - psi (2^p.u) (load p) ≤
      2400003 / ((p.H:ℝ)*√(load p)) := by linarith only [g,b.2.2.1]
  apply (mul_le_mul_of_nonneg_right r hx.le).trans
  rw [← div_div,div_mul_cancel₀ _ hx.ne']
  exact div_le_div_of_nonneg_left (by positivity) hW (by exact_mod_cast hh)

end PolylogExtractors.JointCells

end

/-! ## The finite minimax bounds and the uniform limit as deficit and precision grow -/

section

open Classical Finset

namespace PolylogExtractors.JointCells
open Real Highest
variable {A C B n k ρ t s : ℕ} {m : Mode} {p : CellCase}

theorem minimax_of (h : Curve A) : ErrorProfileAt A := by
  refine ⟨h,?_⟩
  obtain ⟨C,hc,f⟩ := h
  refine ⟨C+4,by omega,?_⟩
  intro p m hp
  have b := bracket (f m) (relax hp (Nat.le_add_right _ _))
  exact ⟨b,fun _ hw hh hq => convergence hh hq hw (hp.reserves (by omega)) b⟩

end PolylogExtractors.JointCells

end

/-! ## Any fixed power of the logarithmic scale fits in the input -/

section

namespace PolylogExtractors.Harvest.Scale
open Classical Finset Maximum

variable {n C d : ℕ}

theorem eventual (C d : ℕ) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → C * scale n ^ d ≤ n := by
  let a := (d+1).factorial
  let h := 21+2*d+a*2*C*2^d
  refine ⟨2^h,(show 2 ≤ h by unfold h;omega).trans Nat.lt_two_pow_self.le,?_⟩
  intro n hn
  have nh := (show 2 ≤ h by unfold h;omega).trans (Nat.lt_two_pow_self.le.trans hn)
  have hv : h < Nat.clog 2 (2*n) :=
    (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by omega)
  let m := Nat.clog 2 (2*n)-1
  let x := m-d
  have hu : scale n ≤ 2*x := by unfold x m scale; unfold h at hv;omega
  have hx : a*2*C*2^d ≤ x := by unfold x m;unfold h at hv;omega
  have he : x^(d+1) ≤ a*m.choose (d+1) := by
    rw [show x = m+1-(d+1) by unfold x;omega,←Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.pow_sub_le_descFactorial m (d+1)
  have hl : 2^m < 2*n := Nat.pow_pred_clog_lt_self 2 (by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < a*2 from Nat.mul_pos
    (Nat.factorial_pos _) (by decide))
  calc
    _ ≤ a*2*(C*(2*x)^d) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu _))
    _ = a*2*C*2^d*x^d := by ring
    _ ≤ x*x^d := Nat.mul_le_mul_right _ hx
    _ = x^(d+1) := (pow_succ' _ _).symm
    _ ≤ a*m.choose (d+1) := he
    _ ≤ a*(2*n) := Nat.mul_le_mul_left _ ((Nat.choose_le_two_pow _ _).trans hl.le)
    _ = _ := (Nat.mul_assoc _ _ _).symm

end PolylogExtractors.Harvest.Scale

end

/-! ## The printed log-squared error is negligible -/

section

namespace PolylogExtractors.Harvest.Scale
open Classical Finset Maximum

variable {n d : ℕ}

theorem bits_bounds (h : 2 ≤ n) : 2 ≤ bits n ∧ bits n ≤ (scale n)^2 := by
  let x := Real.logb 2 (↑(2*n:ℕ))
  have hp : (0:ℝ) < ↑(2*n:ℕ) := by positivity
  have hx : (2:ℝ) ≤ x := by
    refine (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) hp).mpr ?_
    rw [Real.rpow_two]
    exact_mod_cast (show 2^2 ≤ 2*n by omega)
  have hu : x ≤ (scale n : ℝ) := by
    refine (Nat.le_ceil x).trans (Nat.cast_le.mpr ?_)
    unfold x scale
    rw [←show ((2:ℕ):ℝ) = 2 by norm_num,Real.natCeil_logb_natCast]
    omega
  refine ⟨Nat.cast_le (α:=ℝ) |>.mp ?_,Nat.ceil_le.mpr ?_⟩
  · exact le_trans (by norm_num : ((2:ℕ):ℝ) ≤ 2^2)
      ((pow_le_pow_left₀ (by norm_num) hx 2).trans (Nat.le_ceil _))
  rw [Nat.cast_pow]
  exact pow_le_pow_left₀ (by linarith) hu _

theorem negligible (d : ℕ) (hn : 2^d ≤ n) : 1/(2:ℝ)^bits n ≤ 1/(n:ℝ)^d := by
  have ht : 1 ≤ n := (Nat.one_le_pow _ _ (by decide)).trans hn
  let x := Real.logb 2 (↑(2*n:ℕ))
  have below (j : ℕ) (hj : 2^j ≤ 2*n) : (j:ℝ) ≤ x := by
    refine (Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2)
      (by positivity : (0:ℝ) < ↑(2*n:ℕ))).mpr ?_
    rw [Real.rpow_natCast]
    exact_mod_cast hj
  have hc : 2^(Nat.clog 2 n) ≤ 2*n := by
    by_cases h : 1 < n
    · have hj := Nat.pow_pred_clog_lt_self 2 h
      rw [Nat.pred_eq_sub_one] at hj
      have hc := Nat.clog_pos (by decide : 1 < 2) h
      rw [← Nat.sub_add_cancel hc,pow_succ,mul_comm]
      exact Nat.mul_le_mul_left _ hj.le
    have : n = 1 := by omega
    simp [this]
  have t : Nat.clog 2 n*d ≤ bits n := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_mul]
    exact (mul_le_mul (below _ hc) (below d (by omega)) (by positivity)
      (le_trans (by positivity) (below _ hc))).trans (by rw [←sq];exact Nat.le_ceil _)
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) n) d).trans
    ((pow_mul 2 (Nat.clog 2 n) d).symm.le.trans (Nat.pow_le_pow_right (by decide) t))

end PolylogExtractors.Harvest.Scale

end

/-! ## Precision and input lengths for a view at a cut -/

section

namespace PolylogExtractors.Harvest
open Classical Finset Maximum

variable {A C b : ℕ}

/-- The half-integral convention specializes to the desired dyadic error. -/
theorem dyadic (hb : 1 ≤ b) :
    (2:ℝ)^(2*b-2+2)*(1/2^b)^2 = 1 := by
  rw [show 2*b-2+2 = b*2 by omega,pow_mul,div_pow,one_pow]
  exact mul_one_div_cancel (by positivity)

/-- Convert a cut view into a sum extraction request at error 2^(-(b+2)). -/
@[expose] def liftView (i : ViewCases A (3*C)) : Cases A C .sum := by
  refine ⟨⟨i.val.toContext,2*(i.val.b+2)-2⟩,i.property.1,
    (Nat.le_add_right _ _).trans i.property.2.2.2.2.1,
    (Nat.le_add_left _ _).trans i.property.2.2.2.2.1,.inl ?_⟩
  change sufficient A i.val.n i.val.small i.val.ρ
    (C*(scale i.val.n + i.val.u + (2*(i.val.b+2)-2)))
  obtain ⟨_,b,u,r,_,h,g⟩ := i.property
  have e : C*(scale i.val.n + i.val.u + (2*(i.val.b+2)-2)) ≤
      3*C*(scale i.val.n+i.val.b) :=
    (Nat.mul_le_mul_left C (show scale i.val.n + i.val.u + (2*(i.val.b+2)-2) ≤
      3*(scale i.val.n+i.val.b) by unfold scale;omega)).trans_eq (by ring)
  rw [r]
  exact ⟨h,g.imp (fun a => (Nat.mul_le_mul_right _ e).trans a)
    (fun a => (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ e)).trans a)⟩

theorem view_length (i : ViewCases A (3*C)) :
    (liftView i).val.length .sum (liftView i).val.r = i.val.k₁-(2*i.val.b+2) := by
  change i.val.k₁-(i.val.u+(2*(i.val.b+2)-2)) = _
  have := i.property.2.2.1
  omega

end PolylogExtractors.Harvest

end

/-! ## Conditioning on the second summand -/

section

open Classical Finset

namespace PolylogExtractors.Cuts

variable {n k₁ k₂ m : ℕ} {ε : ℝ} {f : V n → Word m}

/-- For independent `(k₁,k₂)`-sources, independent uniform `U` and every `[0,1]`-valued test `T`,
the expected gain `T(y,f(x+y)) − T(y,U)` is at most `ε`. -/
@[expose] def Strong (k₁ k₂ : ℕ) (ε : ℝ) (f : V n → Word m) : Prop :=
  ∀ p q, Source p k₁ → Source q k₂ →
    ∀ T : V n → Word m → ℝ, BoundedTest T →
      (∑ y, q y * ∑ x, p x * gain T y (f (x+y))) ≤ ε

theorem gain_le {Y : Type} {T : Y → Word m → ℝ} (ht : BoundedTest T) (y : Y) (z : Word m) :
    gain T y z ≤ 1 :=
  (sub_le_self _ (Avg.nonneg fun w => (ht y w).1)).trans (ht y z).2

/-- Fix a suffix y. A single test on that suffix dominates all tests,
including tests chosen separately on each path that prints the suffix. -/
theorem best (p : V n → ℝ) (f : V n → Word m) :
    ∃ S : V n → Word m → ℝ, BoundedTest S ∧
      ∀ y (T : Word m → ℝ), (∀ z, 0 ≤ T z ∧ T z ≤ 1) →
        (∑ x, p x * (T (f (x+y)) - avg T)) ≤ ∑ x, p x * gain S y (f (x+y)) := by
  let keep := fun (_ : V n) (_ : Unit) => ()
  let out := fun (y x : V n) (_ : Unit) => f (x+y)
  choose S hS hopt using fun y => TV.optimal p (fun _ : Unit => 1)
    (fun _ _ => 1) keep (out y)
  refine ⟨fun y => S y (),fun y => hS y (),?_⟩
  intro y T hT
  have ht : ∀ (_ : Unit) z, 0 ≤ T z ∧ T z ≤ 1 := fun _ => hT
  have a := (TV.bounded (T := fun _ : Unit => T) ht).trans_eq (hopt y).symm
  simpa only [TV.score,gain,out,keep,Fintype.sum_unique,mul_one] using a

end PolylogExtractors.Cuts

end

/-! ## Linearity and marginals of the labelled continuation -/

section

open Classical Finset

namespace PolylogExtractors.Cuts.Machine

variable {n s : ℕ} (M : Machine n s)

theorem walk_mono {t : ℕ} {v : State s} {T U : V n → List (Move s) → ℝ}
    (h : ∀ z p, T z p ≤ U z p) : M.walk t v T ≤ M.walk t v U := by
  induction t generalizing v T U with
  | zero => simpa only [walk] using h 0 []
  | succ t ih =>
    rw [walk, walk]
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
      (ih fun z p => h _ _) (M.nn t v a)

theorem walk_const (t : ℕ) (v : State s) (c : ℝ) :
    M.walk t v (fun _ _ => c) = c := by
  induction t generalizing v with
  | zero => rw [walk]
  | succ t ih =>
    rw [walk]
    simp_rw [ih]
    rw [← sum_mul, M.norm, one_mul]

theorem walk_sum {I : Type} [Fintype I] (t : ℕ) (v : State s)
    (T : I → V n → List (Move s) → ℝ) :
    M.walk t v (fun z p => ∑ i, T i z p) = ∑ i, M.walk t v (T i) := by
  induction t generalizing v T with
  | zero => simp only [walk]
  | succ t ih =>
    simp only [walk]
    rw [sum_comm (f := fun i a => M.prob t v a * _)]
    apply sum_congr rfl
    intro a _
    rw [← mul_sum]
    exact congrArg (M.prob t v a * ·)
      (ih a.1 fun i z p => T i (emit t a.2 + z) (a :: p))

theorem walk_mul (t : ℕ) (v : State s) (c : ℝ) (T : V n → List (Move s) → ℝ) :
    M.walk t v (fun z p => c * T z p) = c * M.walk t v T := by
  induction t generalizing v T with
  | zero => simp only [walk]
  | succ t ih =>
    simp only [walk, mul_sum]
    apply sum_congr rfl
    intro a _
    rw [ih, mul_left_comm]

theorem walk_nn {t : ℕ} {v : State s} {T : V n → List (Move s) → ℝ}
    (h : ∀ z p, 0 ≤ T z p) : 0 ≤ M.walk t v T :=
  (M.walk_const t v 0).symm.le.trans (M.walk_mono h)

theorem suffix_nn (t : ℕ) (v : State s) (z : V n) : 0 ≤ M.suffix t v z :=
  M.walk_nn fun _ _ => by split <;> norm_num

theorem walk_marginal (t : ℕ) (v : State s) (f : V n → ℝ) :
    M.walk t v (fun y _ => f y) = ∑ y, M.suffix t v y * f y := by
  have e := M.walk_sum t v (fun y z _ => f y * if z = y then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true] at e
  rw [e]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_comm (M.suffix ..)]
  simpa only [suffix, mul_ite, mul_one, mul_zero] using
    (M.walk_mul t v (f y) fun z _ => if z = y then 1 else 0)

theorem suffix_total (t : ℕ) (v : State s) : ∑ y, M.suffix t v y = 1 := by
  simpa only [walk_const, mul_one] using (M.walk_marginal t v fun _ => 1).symm

end PolylogExtractors.Cuts.Machine

end

/-! ## Transport the active prefix law along one layer -/

section

open Classical Finset

namespace PolylogExtractors.Cuts.Machine

variable {n s h t : ℕ} (M : Machine n s)

/-- Active path weights indexed by current state and emitted prefix. -/
abbrev Active (n s : ℕ) := State s → V n → ℝ

/-- Total weight of active paths across all states and prefixes. -/
@[expose] def mass (A : Active n s) : ℝ := ∑ v, ∑ x, A v x

/-- Propagate paths past the stopping test, updating the state and emitted prefix. -/
@[expose] def forward (h t : ℕ) (A : Active n s) (w : State s) (y : V n) : ℝ :=
  ∑ v, ∑ x, ∑ a : Move s, (if M.stop h (t+1) v then 0 else A v x) * M.prob t v a *
    (if (w,y) = (a.1,x + emit t a.2) then 1 else 0)

theorem forward_nn {A : Active n s} (ha : ∀ v x, 0 ≤ A v x) (w : State s) (y : V n) :
    0 ≤ M.forward h t A w y := by
  refine sum_nonneg fun v _ => sum_nonneg fun x _ => sum_nonneg fun a _ =>
    mul_nonneg (mul_nonneg ?_ (M.nn ..)) ?_
  · split
    · exact le_rfl
    · exact ha _ _
  · split <;> norm_num

private theorem push {I : Type} [Fintype I] (a : I → ℝ) (g : I → State s × V n)
    (U : State s → V n → ℝ) :
    (∑ w, ∑ y, (∑ i, a i * if (w,y) = g i then 1 else 0) * U w y) =
      ∑ i, a i * U (g i).1 (g i).2 := by
  let t (z : State s × V n) := U z.1 z.2
  have hh :
      (∑ z : State s × V n, (∑ i, a i * if z = g i then 1 else 0) * t z) =
        ∑ i, a i * t (g i) := by
    simp only [sum_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [sum_comm]
    simp only [sum_ite_eq',mem_univ,ite_true]
  rw [Fintype.sum_prod_type] at hh
  exact hh

theorem step (h t : ℕ) (A : Active n s) (U : State s → V n → ℝ) :
    (∑ w, ∑ y, M.forward h t A w y * U w y) =
      ∑ v, if M.stop h (t+1) v then 0 else
        ∑ x, A v x * ∑ a, M.prob t v a * U a.1 (x + emit t a.2) := by
  have e := push
    (fun i : State s × V n × Move s =>
      (if M.stop h (t+1) i.1 then 0 else A i.1 i.2.1) * M.prob t i.1 i.2.2)
    (fun i => (i.2.2.1, i.2.1 + emit t i.2.2.2)) U
  simp only [Fintype.sum_prod_type] at e
  simp only [forward,Fintype.sum_prod_type]
  rw [e]
  refine sum_congr rfl fun v _ => ?_
  by_cases hh : M.stop h (t+1) v <;> simp [hh, mul_sum, mul_assoc]

end PolylogExtractors.Cuts.Machine

end
