module

public import PEVaryRowLogProgram
public import WMultiBase
import WVote

public section
noncomputable section

/-! # Precision of the comparison, before paying for marked values -/

section

namespace PolylogExtractors.Vary

open Tower

theorem cheaper {a b : ℕ} (h : a ≤ b) : 1/(2:ℝ)^b ≤ 1/2^a := by
  simpa only [pow_zero,one_mul] using History.Schedule.scaled_fee (a := 0) (by omega : 0+a ≤ b)

variable {n r j N a v t h : ℕ}

theorem number_cap (hn : N ≤ 2*n) : (N:ℝ) ≤ (2:ℝ)^scale n := by
  have a : N ≤ 2^scale n :=
    hn.trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)))
  exact_mod_cast a

theorem price_bound (hr : r ≤ 2*n) (hn : N ≤ 2*n)
    (hp : scale n + scale n + a ≤ deg j) : price r N j ≤ 2*(1/2^a) := by
  have h₁ : (r:ℝ)*(N/2^deg j) ≤ 1/2^a := by
    rw [← mul_div_assoc]
    refine (div_le_div_of_nonneg_right
      (mul_le_mul (number_cap hr) (number_cap hn) (by positivity) (by positivity))
      (by positivity)).trans ?_
    rw [← pow_add,← mul_one_div]
    exact History.Schedule.scaled_fee hp
  rw [price,two_mul]
  exact add_le_add h₁ (cheaper (by omega))

theorem compare_bound (hr : r ≤ 2*n) (hp : scale n + a ≤ deg j)
    (ht : 1 ≤ t) (hv : v ≤ t*deg j) (hh : 100*t*deg j ≤ h) :
    (2:ℝ)^v*pieceCost r j h ≤ 5*(1/2^a) := by
  have h₀ := Nat.le_mul_of_pos_left (deg j) ht
  rw [Nat.mul_assoc] at hh
  have h₁ : (2:ℝ)^v*((r:ℝ)*2^(2*deg j)*(1/2^h)) ≤ 1/2^a := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (number_cap hr) (by positivity)) (by positivity))
      (by positivity)).trans ?_
    rw [← mul_assoc,← pow_add,← pow_add]
    exact History.Schedule.scaled_fee (by omega)
  have h₂ : (2:ℝ)^v*(1/2^((h:ℝ)/3)) ≤ 1/2^a := by
    refine le_trans ?_ (History.Schedule.scaled_fee (a := v) (c := h/3) (e := a) (by omega))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply one_div_le_one_div_of_le (by positivity)
    rw [← Real.rpow_natCast (2:ℝ) (h/3)]
    apply Real.rpow_le_rpow_of_exponent_le one_le_two
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3)]
    exact_mod_cast (by omega : h/3*3 ≤ h)
  have h₃ := History.Schedule.scaled_fee (a := v) (c := h) (e := a) (by omega)
  simp only [pieceCost,localCost,mul_add]
  linarith only [h₁,h₂,h₃]

theorem charges (hr : r ≤ 2*n) (hn : N ≤ 2*n)
    (hp : scale n + scale n + (a+5) ≤ deg j)
    (ht : 1 ≤ t) (hv : v ≤ t*deg j) (hh : 100*t*deg j ≤ h) :
    price r N j + (2:ℝ)^v*pieceCost r j h + 1/2^(a+5) ≤ 1/2^a := by
  have u := price_bound hr hn hp
  have z := compare_bound hr (by omega : scale n+(a+5) ≤ deg j) ht hv hh
  have c := History.Schedule.scaled_fee (a := 5) (c := a+5) (e := a) (by omega)
  have d : 0 ≤ 1/(2:ℝ)^(a+5) := by positivity
  linarith only [u,z,c,d]

end PolylogExtractors.Vary

end

/-! ## Numerical tuples and the single distinguished selector value -/

section

open Classical
namespace PolylogExtractors.Vary

open Thick Compression Tower Finset Lift

variable {v L T n r d h i j s l b R J k a K e u m : ℕ} {F : Word n → Word n → ℝ}
variable {μ ν ω : Word n → ℝ}
  {σ : Word n → Word s} {f g : Changes n r}
  {C : Word l → Word (deg j+deg j) → Word d} {B : Word n → Event r d}
  {E : Word s → Word n → Word (deg i+deg i)} {o : Bundle r s}

private theorem fixed_answer (e : ∀ u x y, E u (x+y) = E u x + E u y)
    {x y : Word n} (ho : Compression.choice σ f g x y = o) :
    (fun t => reply j C (side f x t+side g y t)
          (Replace.block t (products i l (firstStage E f o) (firstStage E g o) x y))) =
      fun t => output i j σ E C (sums f g x y t) := by
  subst o
  funext t
  simp only [products,Replace.table,Replace.block_batch,firstStage,
    output,Compression.choice,sums,Pi.add_apply,e]

theorem one_tuple (shape : Shape i j l r T J h L K e m u b k)
    (hA : Profile (fun x y => F x y * ind (keep σ f g o x y)) h L)
    (hM : Profile (fun x y => ind (keep σ f g o x y)) h L)
    (p : Source μ a) (z : Source ν a) (unitF : ∀ x y, |F x y| ≤ 1) (w : Weight ω)
    (Eadd : ∀ u x y, E u (x+y) = E u x + E u y)
    (hb : Comparison.Controls r l (deg j) d h J C)
    {S U : Finset (Word n)}
    (hf : Replace.Light μ S (E (o none)) b) (hg : Replace.Light ν U (E (o none)) b)
    (B : Word n → Event r d) :
    onBox μ ν (S,U) (fun x y => if Compression.choice σ f g x y = o then
      actual f g F ω B (output i j σ E C) x y else 0) ≤
    onBox μ ν (S,U) (fun x y => if Compression.choice σ f g x y = o then
      price r n j else 0) + pieceCost r j h := by
  have hn (x y) : |F x y * ind (keep σ f g o x y)| ≤ ind (keep σ f g o x y) := by
    rw [abs_mul, abs_of_nonneg (Compression.unit _).1]
    exact mul_le_of_le_one_left (Compression.unit _).1 (unitF x y)
  have dist (x y) (hxy : 0 < ind (keep σ f g o x y)) :
      ∀ u, (side f x + side g y) (some u) ≠ (side f x + side g y) none := by
    have h' : keep σ f g o x y := by
      by_contra h₀
      simp [ind, h₀] at hxy
    exact h'.2
  have main := compare_box (f := firstStage E f o) (w := firstStage E g o)
    shape p z hf hg hb hA hM w hn dist B
  apply sub_le_iff_le_add'.mp
  refine le_trans ?_ main
  simp only [onBox,← sum_sub_distrib, ← mul_sub]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (p.1 x) (z.1 y))
  by_cases ht : Compression.choice σ f g x y = o
  · simp only [score,Pi.add_apply]
    rw [fixed_answer Eadd ht]
    by_cases hd : distinct f g x y
    · simp only [keep,ht,hd,true_and,ind,actual,↓reduceIte,mul_one,one_mul]
      exact le_of_eq (by ring)
    · have hr : 0 ≤ price r n j := by unfold price; positivity
      simp [keep,ht,hd,ind,actual,hr]
  · simp [keep,ht,ind]

end PolylogExtractors.Vary

end

/-! ## Summing fixed-tuple comparisons before releasing the chosen projection -/

section

open Classical
namespace PolylogExtractors.Vary

open Compression Tower Finset Lift

variable {L T n r d h i j s l b J k N K e u m : ℕ} {F : Word n → Word n → ℝ}
  {μ ν ω : Word n → ℝ} {σ : Word n → Word s}
  {C : Word l → Word (deg j+deg j) → Word d}
  {E : Word s → Word n → Word (deg i+deg i)} {A δ ε : ℝ}

/-- Total error from fixed-tuple comparisons, summing over projection choices and discarding
marked values. -/
@[expose] def total (r s n j h : ℕ) (A ε δ : ℝ) :=
  price r n j + (2:ℝ)^((r+1)*s)*pieceCost r j h + 2*(A*ε+δ)

theorem fixed_weight (shape : Shape i j l r T J h L K e m u b k)
    (p : Source μ N) (z : Source ν N) (unitF : ∀ x y, |F x y| ≤ 1) (w : Weight ω)
    (Eadd : ∀ u x y, E u (x+y) = E u x + E u y)
    (hc : Comparison.Controls r l (deg j) d h J C)
    (hm : Readout.Marked E N b ε) (dom : Folded.Domination N A δ σ) (hA : 0 ≤ A)
    (f g : Changes n r)
    (profiles : ∀ o : Bundle r s,
      Profile (fun x y => F x y * ind (keep σ f g o x y)) h L ∧
      Profile (fun x y => ind (keep σ f g o x y)) h L) :
    let G := output i j σ E C
    distance μ ν (fun x y => (if distinct f g x y then F x y else 0)*ω x)
      (fun x y => (y,other G f g x y)) (fun x y => G (x+y)) ≤ total r s n j h A ε δ := by
  intro G
  obtain ⟨B,eq⟩ := witness G μ ν f g F ω
  rw [eq]
  have step (o : Bundle r s) := one_tuple (f := f) (g := g) (o := o)
    shape (profiles o).1 (profiles o).2 p z unitF w Eadd hc
    (Folded.light μ E b (o none)) (Folded.light ν E b (o none)) B
  have sum := sum_le_sum (s := univ) fun o _ => step o
  rw [sum_add_distrib, sum_const, card_univ, Compression.size, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat] at sum
  have cap (x y) : |actual f g F ω B G x y| ≤ 1 := by
    unfold actual
    split
    · rw [abs_mul,abs_mul]
      exact (mul_le_of_le_one_right (by positivity) (bounded _ _)).trans
        ((mul_le_of_le_one_right (abs_nonneg _) (w x)).trans (unitF x y))
    simp
  refine (Folded.discard p z hm dom hA f g cap).trans ?_
  refine add_le_add (sum.trans (add_le_add ?_ le_rfl)) le_rfl
  exact Folded.kept_bound p z (by unfold price; positivity) E b σ f g

end PolylogExtractors.Vary

end

/-! ## The domination and marking terms at the requested precision -/

section

namespace PolylogExtractors.Vary.LogCase

variable {u : Adviser} {v : Picker} (w : LogCase u v)
/-- Domination factor 2^⌊9s/100⌋ controlling the selected projection's contribution to discarded
mass. -/
abbrev A : ℝ := 2^(9*w.job.s/100)
/-- Additive domination error 2^(−2s) for the s-bit projection choice. -/
abbrev δ : ℝ := 1/2^(2*w.job.s)

theorem discard : 2*(w.A*w.ε+w.δ) ≤ 1/2^(w.p.a+5) := by
  have a : w.p.a ≤ w.job.P := w.job.params.2.1
  have b := w.job.lower
  have f : 20 ≤ w.job.P := w.job.log_pos.trans w.job.params.1
  have m := w.many
  have k : 5*w.job.m ≤ 4*w.p.k := w.range.2
  have g :=
    History.Schedule.scaled_fee (a := 9*w.job.s/100) (c := 19*w.job.s/100) (e := w.p.a+8) (by omega)
  have i : w.A*(2^w.job.m/2^w.p.k) ≤ 1/2^(w.p.a+8) := by
    rw [A,← mul_div_assoc,← pow_add,← mul_one_div]
    exact History.Schedule.scaled_fee (by omega)
  have h : w.δ ≤ 1/2^(w.p.a+8) := cheaper (by omega)
  have j : 0 ≤ 1/(2:ℝ)^(w.p.a+8) := by positivity
  refine le_trans ?_ (History.Schedule.scaled_fee (a := 3) (c := w.p.a+8) (e := w.p.a+5) (by omega))
  change w.A*(1/2^(19*w.job.s/100)) ≤ _ at g
  rw [ε,mul_add w.A]
  linarith only [g,i,h,j]

theorem cost (r : ℕ) (hr : r ≤ w.p.R) :
    total r w.job.s w.p.n w.job.j w.job.h w.A w.ε w.δ ≤ 1/2^w.p.a := by
  have hn : r+1 ≤ w.p.n := (Nat.succ_le_succ hr).trans w.job.limit
  have cap : scale w.p.n + scale w.p.n + (w.p.a+5) ≤ w.job.b := w.job.key_lower.2.2
  exact (add_le_add le_rfl w.discard).trans (charges (by omega) (by omega) cap
    (Nat.succ_pos w.p.R) (Nat.mul_le_mul (Nat.succ_le_succ hr) w.job.key_lower.2.1)
    w.job.bounds.start)

end PolylogExtractors.Vary.LogCase

end

/-! ## Charging a fixed initial precision once per factor -/

section

open Classical Finset WalshRank WalshRank.Product
namespace PolylogExtractors.Lift.Weighted

theorem step {n R B P : ℕ} (M : Level R → CM n)
    (hM : ∀ j, (M j).rank ≤ 2^(B*(P+j.val))) (j : Level R) :
    (delta M j).rank ≤ 2^(B*(P+j.val)+1) := by
  rw [pow_succ', two_mul]
  unfold delta
  split
  · let t : Level R := ⟨j.val-1, by omega⟩
    change (M j - M t).rank ≤ _
    have hn : (-M t).rank = (M t).rank := by
      rw [← neg_one_smul ℂ (M t)]
      exact Matrix.rank_smul_of_mem_nonZeroDivisors _
        (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr (one_ne_zero : (1:ℂ) ≠ 0)))
    rw [sub_eq_add_neg]
    refine (rank_add_le _ _).trans ?_
    rw [hn]
    refine Nat.add_le_add (hM _) ((hM t).trans (Nat.pow_le_pow_right (by decide) ?_))
    exact Nat.mul_le_mul_left B (Nat.add_le_add_left (Nat.sub_le j.val 1) _)
  · rw [sub_zero]
    exact (hM j).trans (Nat.le_add_right _ _)

theorem charge {p P k : ℕ} (ρ : ℕ) (hk : p ≤ k) (hi : p*P ≤ k) :
    (p+k+p) + (64*(ρ+1)*(p*P + (p+k)) + p) ≤ 196*(ρ+1)*k := by
  have hv := Nat.mul_le_mul_left (64*(ρ+1)) (show p*P + (p+k) ≤ 3*k by omega)
  have hu : 4*k ≤ 4*(ρ+1)*k := Nat.mul_le_mul_right _ (by omega)
  rw [show 196*(ρ+1)*k = 64*(ρ+1)*(3*k) + 4*(ρ+1)*k by ring]
  omega

end PolylogExtractors.Lift.Weighted

end

/-! ## An amplification budget proportional to the final precision -/

section

namespace PolylogExtractors.Lift.Weighted

theorem budget {z q : ℕ} (hz : 4 ≤ z) (hq : z ≤ q) :
    ∃ s : ℕ, q + 2*s ≤ z*s ∧ z*s ≤ 4*q := by
  have hi := Nat.mod_lt q (show 0 < z by omega)
  have hd := Nat.div_add_mod q z
  have hu : q ≤ z*(q/z+1) := by rw [mul_add, mul_one]; omega
  have hv : 4*(q/z+1) ≤ z*(q/z+1) := Nat.mul_le_mul_right _ hz
  refine ⟨2*(q/z+1), ?_, ?_⟩
  · rw [mul_left_comm z]
    omega
  · rw [mul_left_comm z, mul_add z, mul_one]
    omega

theorem rank_charge (ρ : ℕ) {z q s : ℕ} (hz : 4 ≤ z) (hu : z*s ≤ 4*q) :
    (2 * 2^((ρ+1)*z))^(2*(2*s)) ≤ 2^(32*(ρ+1)*q) := by
  rw [← pow_succ', ← pow_mul]
  refine Nat.pow_le_pow_right (by decide) ?_
  have h1 : 1 ≤ (ρ+1)*z := Nat.mul_pos (Nat.succ_pos _) (by omega)
  calc
    _ ≤ (2*((ρ+1)*z))*(2*(2*s)) := Nat.mul_le_mul_right _ (by omega)
    _ = 8*(ρ+1)*(z*s) := by ring
    _ ≤ 8*(ρ+1)*(4*q) := Nat.mul_le_mul_left _ hu
    _ = _ := by ring

end PolylogExtractors.Lift.Weighted

end

/-! ## Counting failures with a weight adapted to the original accuracy -/

section

open Classical Finset
namespace PolylogExtractors.Lift.Weighted

theorem tail {Ω : Type} [Fintype Ω] {p : Ω → ℝ} (hp : ∀ w, 0 ≤ p w)
    (h1 : ∑ w, p w = 1) (bad : Ω → Prop) {z q s : ℕ}
    (he : (∑ w, if bad w then p w else 0) ≤ 1/(2:ℝ)^z)
    (hb : q + 2*s ≤ z*s) :
    (∑ a : Fin (2*s) → Ω, if s ≤ (univ.filter fun i => bad (a i)).card
      then ∏ i, p (a i) else 0) ≤ 1/(2:ℝ)^q := by
  let v (w : Ω) := p w * (if bad w then (2:ℝ)^z else 1)
  have hv (w : Ω) : 0 ≤ v w := mul_nonneg (hp w) (by split <;> positivity)
  have hu : ∑ w, v w ≤ 2 := by
    have he' := (le_div_iff₀ (by positivity)).mp he
    rw [sum_mul] at he'
    calc
      _ ≤ ∑ w, (p w + (if bad w then p w else 0)*(2:ℝ)^z) := by
        refine sum_le_sum fun w _ => ?_
        dsimp [v]
        split <;> simp [hp w]
      _ ≤ _ := by rw [sum_add_distrib, h1]; linarith
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(2*s) by positivity)
  rw [mul_assoc, ← pow_add, one_mul, sum_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (sum_nonneg fun w _ => hv w) hu (2*s))
  rw [Fintype.sum_pow]
  refine sum_le_sum fun a _ => ?_
  split_ifs with h
  · simp only [v, prod_mul_distrib, prod_ite, prod_const_one, mul_one, prod_const, ← pow_mul]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) ?_)
      (prod_nonneg fun i _ => hp _)
    exact hb.trans (Nat.mul_le_mul_left _ h)
  · rw [zero_mul]
    exact prod_nonneg fun i _ => hv _

end PolylogExtractors.Lift.Weighted

end
