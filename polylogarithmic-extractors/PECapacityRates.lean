module

public import PEBookResults
import PECapacity
import Mathlib.Algebra.Order.Floor.Semifield

/-! # From the finite inequalities to rates -/

public section
noncomputable section

namespace PolylogExtractors.SplitState

open Filter
open scoped Topology

/-- Divide the two finite converses by the total length of the two states. -/
theorem capacity_upper :
  ∀ (t : ℕ) (d : Bool) (ℓ m : ℕ → ℕ) (α R : ℝ), 1 ≤ t → α < 1 →
    Tendsto (fun n => (ℓ n : ℝ)/n) atTop (𝓝 α) →
    Tendsto (fun n => (m n : ℝ)/(2*(n : ℝ))) atTop (𝓝 R) →
    (∀ᶠ n : ℕ in atTop, 1 ≤ m n ∧
      ∃ (b : ℕ) (μ : Word (m n) → WordPair n → ℝ) (D : Decoder n (m n)),
        2 ≤ b ∧ (∀ z, Source (μ z) 0) ∧ (∀ z x, 0 < μ z x → D x = some z) ∧
        PrivateList ⟨n,m n,ℓ n,b⟩ d t μ D) →
    R ≤ (1-α)/((if d then 2*t else t+1 : ℕ) : ℝ) := by
  intro t d ℓ m α R ht hα hℓ hm codes
  let a := if d then 2*t else t+1
  let c := t+7
  have ha : (0 : ℝ) < a := Nat.cast_pos.mpr (by unfold a; split <;> omega)
  change R ≤ (1-α)/(a : ℝ)
  rw [le_div_iff₀' ha,le_sub_iff_add_le]
  have upper : Tendsto (fun n : ℕ => 1+(c : ℝ)/n) atTop (𝓝 1) := by
    simpa only [add_zero] using (tendsto_const_div_atTop_nhds_zero_nat (c : ℝ)).const_add 1
  refine le_of_tendsto_of_tendsto ((hm.const_mul (a : ℝ)).add hℓ) upper ?_
  filter_upwards [codes,eventually_gt_atTop (0 : ℕ),hℓ.eventually_lt_const hα] with n code hn hl
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hle : ℓ n ≤ n := Nat.cast_le.mp ((div_lt_one hn').mp hl).le
  obtain ⟨hp,b,μ,D,hb,s,ok,w⟩ := code
  have cost := margins.1 ⟨n,m n,ℓ n,b⟩ t d ht hp hb hle μ D s ok w
  have finite : a*m n+2*ℓ n ≤ 2*(n+c) := by
    unfold a c
    cases d
    · have h : (t+1)*m n+2*ℓ n+2*b ≤ 2*n+t+11 := cost.2.1 rfl
      change (t+1)*m n+2*ℓ n ≤ 2*(n+(t+7))
      omega
    · have h : t*m n+ℓ n+2*b ≤ n+t+7 := cost.2.2 rfl
      change (2*t)*m n+2*ℓ n ≤ 2*(n+(t+7))
      rw [Nat.mul_assoc 2 t]
      omega
  change (a : ℝ)*((m n : ℝ)/(2*(n : ℝ)))+(ℓ n : ℝ)/n ≤ 1+(c : ℝ)/n
  calc
    _ = ((a : ℝ)*m n+2*(ℓ n : ℝ))/(2*(n : ℝ)) := by
      rw [add_div,mul_div_assoc (a : ℝ),mul_div_mul_left _ _ two_ne_zero]
    _ ≤ 2*((n : ℝ)+c)/(2*(n : ℝ)) :=
      div_le_div_of_nonneg_right (by exact_mod_cast finite) (mul_pos zero_lt_two hn').le
    _ = 1+(c : ℝ)/n := by
      rw [mul_div_mul_left _ _ two_ne_zero,add_div,div_self hn'.ne']

private theorem rounded_ratio {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ => (⌊c*(n:ℝ)⌋₊ : ℝ)/n) atTop (𝓝 c) :=
  (tendsto_nat_floor_mul_div_atTop hc).comp tendsto_natCast_atTop_atTop

/-- A strict inequality in the limit leaves a fixed reciprocal margin. -/
private theorem fractional_slack {f : ℕ → ℕ} {x : ℝ} {k : ℕ}
    (hf : Tendsto (fun n => (f n : ℝ)/n) atTop (𝓝 x)) (hx : x < (k:ℝ)) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ᶠ n in atTop, n ≤ q*(k*n-f n) := by
  obtain ⟨r,hr⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
  let q := r+1
  have hq : 1 ≤ q := Nat.succ_pos r
  have e : x < (k:ℝ)-1/(q:ℝ) := by
    rw [show (q:ℝ) = (r:ℝ)+1 by simp [q]]
    linarith only [hr]
  refine ⟨q,hq,?_⟩
  filter_upwards [eventually_gt_atTop 0, hf.eventually_lt tendsto_const_nhds e] with n hn h
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q from hq)
  have d : (f n:ℝ) < ((k:ℝ)-1/(q:ℝ))*n := (div_lt_iff₀ hn').mp h
  rw [sub_mul, one_div_mul_eq_div] at d
  have hle : f n ≤ k*n := by
    have w : (f n:ℝ) ≤ (k:ℝ)*n := d.le.trans (sub_le_self _ (by positivity))
    exact_mod_cast w
  have w : (n:ℝ) < (q:ℝ)*((k*n-f n : ℕ):ℝ) := by
    rw [Nat.cast_sub hle, Nat.cast_mul, mul_comm (q:ℝ)]
    apply (div_lt_iff₀ hq').mp
    linarith only [d]
  exact_mod_cast w.le

/-- Apply a finite construction whose cost is linear in message and transcript lengths. -/
private theorem rate_from_margin {α R : ℝ} {ℓ : ℕ → ℕ} {goal : Params → Prop}
    (hα : α < 1) (hℓ : Tendsto (fun n => (ℓ n : ℝ)/n) atTop (𝓝 α)) (hR : 0 < R)
    (a b k : ℕ) (gap : (a:ℝ)*(2*R)+(b:ℝ)*α < (k:ℝ))
    (build : ∀ q : ℕ, 1 ≤ q → ∃ v N : ℕ, 1 ≤ v ∧
      ∀ p : Params, N ≤ p.n → 1 ≤ p.m → 1 ≤ p.b → v*p.b ≤ p.n →
        p.n ≤ q*(k*p.n-(a*p.m+b*p.ℓ)) → goal p) :
    Achieves ℓ R goal := by
  let m := fun n : ℕ => ⌊2*R*(n:ℝ)⌋₊
  have hpos : 0 < 2*R := by positivity
  have hm : Tendsto (fun n => (m n : ℝ)/n) atTop (𝓝 (2*R)) := rounded_ratio hpos.le
  have cost : Tendsto (fun n => ((a*m n+b*ℓ n : ℕ):ℝ)/n) atTop
      (𝓝 ((a:ℝ)*(2*R)+(b:ℝ)*α)) := by
    simpa only [Nat.cast_add, Nat.cast_mul, add_div, mul_div_assoc] using
      (hm.const_mul (a:ℝ)).add (hℓ.const_mul (b:ℝ))
  obtain ⟨q,hq,good⟩ := fractional_slack (f := fun n => a*m n+b*ℓ n) cost gap
  obtain ⟨v,N,hv,H⟩ := build q hq
  refine ⟨v,hv,?_,?_,?_⟩
  · simpa only [← div_mul_eq_div_div_swap, show 2*R/2 = R by ring] using hm.div_const 2
  · simpa only [one_div_mul_eq_div, Nat.floor_div_eq_div] using
      rounded_ratio (show 0 ≤ 1/(v:ℝ) by positivity)
  have messages : ∀ᶠ n in atTop, 1 ≤ m n :=
    (tendsto_nat_floor_mul_atTop (2*R) hpos).eventually (eventually_ge_atTop 1)
  have comm : ∀ᶠ n in atTop, ℓ n ≤ n := by
    filter_upwards [eventually_gt_atTop 0, hℓ.eventually_lt tendsto_const_nhds hα] with n hn h
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    exact_mod_cast ((div_lt_one hn').mp h).le
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop v, messages, comm, good]
    with n hn hvn hmn hc hg
  have hb : 1 ≤ n/v := (Nat.le_div_iff_mul_le hv).mpr ((one_mul v).trans_le hvn)
  have pay : v*(n/v) ≤ n := (Nat.mul_comm _ _).trans_le (Nat.div_mul_le_self _ _)
  exact ⟨hc,hmn,hb,H ⟨n,m n,ℓ n,n/v⟩ hn hmn hb pay hg⟩

/-- Every strictly smaller positive rate is attainable at positive error exponent. -/
theorem achievable_rates :
  ∃ A C : ℕ, 1 ≤ A ∧ 1 ≤ C ∧
    (∀ d : Bool,
      Family (fun i : ManyCases A C d => i.val.1) (fun i => i.val.1.args ++ [i.val.2])
        (fun i => ManyWorks i.val.1 d i.val.2)) ∧
    ∀ t : ℕ, 1 ≤ t → ∀ (α : ℝ) (ℓ : ℕ → ℕ) (R : ℝ), α < 1 →
      Tendsto (fun n => (ℓ n : ℝ)/n) atTop (𝓝 α) → 0 < R →
      (R < (1-α)/(2*(t:ℝ)) → Achieves ℓ R (fun p => ManyRoom A C true p t)) ∧
      (R < (1-α)/(if t % 2 = 1 then (t:ℝ)+1 else (t:ℝ)+2) →
        Achieves ℓ R (fun p => ManyRoom A C false p t)) ∧
      (R < (1-α)/((t:ℝ)+1) → Achieves ℓ R (fun p =>
        ∃ (E : Encoder p.n p.m (2*p.n-p.m)) (D : Decoder p.n p.m), ManyWorks p false t E D)) := by
  obtain ⟨_,A,C,hA,hC,F,total⟩ := margins
  refine ⟨A,C,hA,hC,F,?_⟩
  intro t ht α ℓ R hα hℓ hR
  have code (d : Bool) :
      R < (1-α)/(2*((if d then t else t/2+1 : ℕ):ℝ)) →
        Achieves ℓ R (fun p => ManyRoom A C d p t) := by
    let a := if d then t else t/2+1
    have ha : 0 < a := by unfold a; split <;> omega
    intro hr
    have e : R*(2*(a:ℝ)) < 1-α :=
      (lt_div_iff₀ (show 0 < 2*(a:ℝ) by positivity)).mp hr
    refine rate_from_margin hα hℓ hR a 1 1 ?_ ?_
    · rw [Nat.cast_one, one_mul, show (a:ℝ)*(2*R) = R*(2*(a:ℝ)) by ring]
      exact lt_sub_iff_add_lt.mp e
    intro q hq
    obtain ⟨v,N,hv,H⟩ := total t q ht hq
    refine ⟨v,N,hv,?_⟩
    intro p hn hm hb hp hg
    simp only [Nat.one_mul] at hg
    rw [Nat.add_comm (a*p.m)] at hg
    exact (H p hn hm hb hp).1 d hg
  refine ⟨code true,?_,?_⟩
  · intro hr
    have e : (if t % 2 = 1 then (t:ℝ)+1 else (t:ℝ)+2) = 2*((t/2+1:ℕ):ℝ) := by
      split <;> norm_cast <;> omega
    rw [e] at hr
    exact code false hr
  intro hr
  refine rate_from_margin hα hℓ hR (t+1) 2 2 ?_ ?_
  · have e := (lt_div_iff₀ (show 0 < (t:ℝ)+1 by positivity)).mp hr
    push_cast
    rw [show ((t:ℝ)+1)*(2*R) = 2*(R*((t:ℝ)+1)) by ring]
    linarith only [e]
  intro q hq
  obtain ⟨v,N,hv,H⟩ := total t q ht hq
  exact ⟨v,N,hv,fun p hn hm hb hp => (H p hn hm hb hp).2⟩

end PolylogExtractors.SplitState
