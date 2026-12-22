module

public import PEApplicationsMove

public section
noncomputable section

/-! # The unconditional atom bound survives each deletion -/

section

open Classical Finset

namespace PolylogExtractors.Cuts.Machine

variable {n s : ℕ} (M : Machine n s) {t h : ℕ} {A : Active n s} {c : ℝ}

theorem mass_forward (h t : ℕ) (A : Active n s) :
    mass (M.forward h t A) =
      ∑ v, if M.stop h (t+1) v then 0 else ∑ x, A v x := by
  simpa only [mass,mul_one,norm] using M.step h t A (fun _ _ => 1)

theorem mass_le (ha : ∀ v x, 0 ≤ A v x) : mass (M.forward h t A) ≤ mass A := by
  rw [mass_forward]
  apply sum_le_sum
  intro v _
  split
  · exact sum_nonneg fun x _ => ha v x
  · exact le_rfl

/-- Joint subprobability of the complete output being z and the walk still running. -/
@[expose] def capped (t : ℕ) (A : Active n s) (c : ℝ) : Prop :=
  ∀ z, (∑ v, ∑ x, A v x * M.walk t v (fun y _ => if x+y = z then 1 else 0)) ≤ c

theorem capped_forward (ha : ∀ v x, 0 ≤ A v x) (hc : M.capped (t+1) A c) :
    M.capped t (M.forward h t A) c := by
  intro z
  rw [M.step h t A (fun v x => M.walk t v (fun y _ => if x+y = z then 1 else 0))]
  refine le_trans ?_ (hc z)
  refine sum_le_sum fun v _ => ?_
  split
  · exact sum_nonneg fun x _ => mul_nonneg (ha v x) (M.walk_nn fun _ _ => by split <;> norm_num)
  · exact le_of_eq (by simp only [walk, add_assoc])

theorem capped_point (ha : ∀ v x, 0 ≤ A v x) (hc : M.capped t A c)
    (v : State s) (x y : V n) : A v x * M.suffix t v y ≤ c := by
  let q (w : State s) (r : V n) :=
    A w r * M.walk t w (fun z _ => if r+z = x+y then 1 else 0)
  have hn (w : State s) (r : V n) : 0 ≤ q w r :=
    mul_nonneg (ha w r) (M.walk_nn fun _ _ => by split <;> norm_num)
  have hh : q v x ≤ c :=
    (single_le_sum (f := q v) (fun r _ => hn v r) (mem_univ x)).trans
      ((single_le_sum (f := fun w => ∑ r, q w r)
        (fun w _ => sum_nonneg fun r _ => hn w r) (mem_univ v)).trans (hc (x+y)))
  simpa only [q,add_right_inj,suffix] using hh

end PolylogExtractors.Cuts.Machine

end

/-! ## Only two letters can lead to the same child -/

section

open Classical Finset

namespace PolylogExtractors.Cuts.Machine

variable {n s : ℕ} {M : Machine n s} {h t : ℕ} {A : Active n s}

theorem letter_bound {v : State s} (hs : ¬ M.stop h (t+1) v)
    (w : State s) (u : F) (z : V n) :
    M.prob t v (w,u) * M.suffix t w z ≤ 1 / 2^h := by
  have no : M.suffix (t+1) v (emit t u + z) ≤ 1 / 2^h :=
    le_of_not_ge fun e => hs ⟨_, e⟩
  unfold suffix at no
  rw [walk] at no
  have a := (single_le_sum (fun a _ => mul_nonneg (M.nn t v a)
    (M.walk_nn fun _ _ => by split <;> norm_num)) (mem_univ (w,u))).trans no
  simpa only [suffix,add_right_inj] using a

theorem child_bound {v : State s} (hs : ¬ M.stop h (t+1) v)
    (w : State s) (z : V n) :
    (∑ a, M.prob t v a * (if a.1 = w then M.suffix t w z else 0)) ≤ 2/2^h := by
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  refine le_trans (sum_le_sum fun u _ => letter_bound hs w u z) ?_
  simp [F, ZMod.card, two_mul]
  exact le_of_eq (by ring)

theorem arrived (ha : ∀ v x, 0 ≤ A v x) (hm : mass A ≤ 1)
    (w : State s) (z : V n) :
    (∑ x, M.forward h t A w x) * M.suffix t w z ≤ 2 / 2^h := by
  have e := M.step h t A (fun v _ => if v = w then M.suffix t w z else 0)
  simp only [mul_ite, mul_zero, ← ite_sum_zero, sum_ite_eq', mem_univ, ite_true] at e
  rw [sum_mul, e]
  refine le_trans ?_ (mul_le_of_le_one_left (by positivity : (0:ℝ) ≤ 2/2^h) hm)
  unfold mass
  rw [sum_mul]
  apply sum_le_sum
  intro v _
  rw [sum_mul]
  split
  · exact sum_nonneg fun x _ => mul_nonneg (ha v x) (by positivity)
  · rename_i hs
    have q := child_bound hs w z
    simp only [mul_ite,mul_zero] at q
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left q (ha v x)

end PolylogExtractors.Cuts.Machine

end

/-! ## The root lies strictly before the stopping line -/

section

open Classical Finset

namespace PolylogExtractors.Cuts.Machine

variable {n s k₁ k₂ b d : ℕ} (M : Machine n s)

/-- Unit mass at the root with zero accumulated output. -/
@[expose] def start (v : State s) (x : V n) : ℝ := if v = M.root ∧ x = 0 then 1 else 0

theorem start_nn (v : State s) (x : V n) : 0 ≤ M.start v x := by
  unfold start
  split <;> norm_num

theorem start_test (T : State s → V n → ℝ) :
    (∑ v, ∑ x, M.start v x * T v x) = T M.root 0 := by
  simp [start,ite_and]

theorem start_mass : mass M.start = 1 := by
  simpa only [mass,mul_one] using M.start_test (fun _ _ => 1)

theorem start_capped {k : ℕ} (h : Source (M.suffix n M.root) k) :
    M.capped n M.start (1/2^k) := by
  intro z
  rw [M.start_test]
  simp only [zero_add]
  exact h.2.2 z

theorem root_early (hd : 2 ≤ d) (h : Source (M.suffix n M.root) (k₁+k₂+2*d-1)) :
    ¬ M.stop (k₂+d) n M.root := by
  rintro ⟨y,hy⟩
  have hh : (2:ℝ)^(k₂+d) < 2^(k₁+k₂+2*d-1) :=
    pow_lt_pow_right₀ (by norm_num) (by omega)
  exact (not_lt_of_ge (hy.trans (h.2.2 y))) (one_div_lt_one_div_of_lt (by positivity) hh)

theorem all_cost :
    (n:ℝ)*2^s*(2 / (2:ℝ)^(s + Nat.clog 2 n + b + 3)) ≤ 1/2^(b+2) := by
  have hh : (n:ℝ) ≤ 2^(Nat.clog 2 n) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n
  have q := mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 2^s)
  refine (mul_le_mul_of_nonneg_right q (by positivity)).trans_eq ?_
  rw [← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
  simp only [pow_add]
  ring

end PolylogExtractors.Cuts.Machine

end

/-! ## Entropy of the two factors at a stopping vertex -/

section

open Classical Finset

namespace PolylogExtractors.Cuts.Machine

variable {n s k₁ k₂ d t : ℕ} {M : Machine n s} {v : State s}

theorem parent_cost (hd : 1 ≤ d) :
    (1:ℝ)/2^(k₁+k₂+2*d-1) = (2/2^d) * (1/2^(k₂+d)) * (1/2^k₁) := by
  have e : (2:ℝ)^(k₁+k₂+2*d-1)*2 = 2^k₁ * 2^k₂ * 2^d * 2^d := by
    rw [← pow_succ, ← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  have q : (2:ℝ)^(k₁+k₂+2*d-1) = 2^k₁ * 2^k₂ * 2^d * 2^d / 2 :=
    (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr e
  rw [q,pow_add]
  ring

theorem stopped_factors {a : V n → ℝ} (hd : 1 ≤ d) (ha : ∀ x, 0 ≤ a x)
    (hs : M.stop (k₂+d) t v)
    (hp : 2/(2:ℝ)^d < ∑ x, a x)
    (hsuf : ∀ y, (∑ x, a x) * M.suffix t v y ≤ 2 / 2^(k₂+d))
    (hfull : ∀ x y, a x * M.suffix t v y ≤ 1 / 2^(k₁+k₂+2*d-1)) :
    Source (fun x => a x / ∑ z, a z) k₁ ∧ Source (M.suffix t v) k₂ := by
  have hpos : 0 < ∑ x, a x := lt_trans (by positivity) hp
  refine ⟨⟨fun x => div_nonneg (ha x) hpos.le, ?_, ?_⟩,
    ⟨M.suffix_nn t v, M.suffix_total t v, ?_⟩⟩
  · rw [← Finset.sum_div, div_self hpos.ne']
  · intro x
    obtain ⟨y, hy⟩ := hs
    apply (div_le_iff₀ hpos).mpr
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 1/2^(k₂+d))
    calc
      _ ≤ a x * M.suffix t v y := mul_le_mul_of_nonneg_left hy (ha x)
      _ ≤ _ := hfull x y
      _ = _ := parent_cost hd
      _ ≤ (∑ x, a x) * (1/2^(k₂+d)) * (1/2^k₁) := by gcongr
      _ = _ := by ring
  · intro y
    apply le_of_mul_le_mul_left _ hpos
    refine (hsuf y).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hp.le
      (by positivity : (0:ℝ) ≤ 1/2^k₂)))
    rw [pow_add]
    exact le_of_eq (by ring)

end PolylogExtractors.Cuts.Machine

end

/-! ## Keep the entire future path after conditioning on the suffix -/

section

open Classical Finset

namespace PolylogExtractors.Cuts.Machine

variable {n m s k₁ k₂ d t : ℕ} {M : Machine n s} {v : State s}
    {T : View s → Word m → ℝ} {f : V n → Word m} {ε : ℝ}

theorem continue_bound {a : V n → ℝ}
    (hf : Strong k₁ k₂ ε f) (ht : BoundedTest T)
    (hp : 0 < ∑ x, a x)
    (ha : Source (fun x => a x / ∑ z, a z) k₁)
    (hs : Source (M.suffix t v) k₂) :
    (∑ x, a x * M.walk t v (fun z p => gain T (t,v,p) (f (x+z)))) ≤
      (∑ x, a x) * ε := by
  let b := ∑ x, a x
  let r := fun x => a x / b
  obtain ⟨S,hS,hmax⟩ := best r f
  let e (z : V n) := ∑ x, r x * gain S z (f (x+z))
  let w (x z : V n) (p : List (Move s)) := gain T (t,v,p) (f (x+z))
  have h : M.walk t v (fun z p => ∑ x, r x * w x z p) ≤ ε :=
    (M.walk_mono (U := fun z _ => e z) fun z p =>
      hmax z (T (t,v,p)) (ht _)).trans
        ((M.walk_marginal t v e).le.trans (hf r _ ha hs S hS))
  rw [M.walk_sum t v (fun x z p => r x * w x z p)] at h
  simp_rw [walk_mul] at h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hp.le)
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  change a x * M.walk t v (w x) = b * (a x / b * M.walk t v (w x))
  rw [← mul_assoc, mul_div_cancel₀ _ (show b ≠ 0 from hp.ne')]

theorem at_stop {h : ℕ} (hs : M.stop h t v) (x : V n) :
    M.stopped h (fun y z => gain T y (f z)) t v x =
      M.walk t v (fun z p => gain T (t,v,p) (f (x+z))) := by
  cases t with
  | zero => simp only [stopped,walk,add_zero]
  | succ t => rw [stopped,ite_eq_left hs]

theorem stop_budget {a : V n → ℝ} (hf : Strong k₁ k₂ ε f) (ht : BoundedTest T)
    (he : 0 ≤ ε) (hd : 1 ≤ d) (ha : ∀ x, 0 ≤ a x)
    (hs : M.stop (k₂+d) t v)
    (hsuf : ∀ y, (∑ x, a x) * M.suffix t v y ≤ 2 / 2^(k₂+d))
    (hfull : ∀ x y, a x * M.suffix t v y ≤ 1 / 2^(k₁+k₂+2*d-1)) :
    (∑ x, a x * M.stopped (k₂+d) (fun y z => gain T y (f z)) t v x) ≤
      (∑ x, a x) * ε + 2 / 2^d := by
  simp_rw [at_stop hs]
  rcases le_or_gt (∑ x, a x) (2/2^d) with small | good
  · refine le_trans (b := ∑ x, a x) ?_ (small.trans (le_add_of_nonneg_left
      (mul_nonneg (sum_nonneg fun x _ => ha x) he)))
    exact sum_le_sum fun x _ => mul_le_of_le_one_right (ha x)
      ((M.walk_mono fun _ _ => gain_le ht _ _).trans_eq (M.walk_const t v 1))
  · obtain ⟨h₁,h₂⟩ := stopped_factors hd ha hs good hsuf hfull
    exact (continue_bound hf ht (lt_trans (by positivity) good) h₁ h₂).trans
      (le_add_of_nonneg_right (by positivity))

end PolylogExtractors.Cuts.Machine

end

/-! ## Charge each possible stopping vertex once -/

section

open Classical Finset

namespace PolylogExtractors.Cuts.Machine

variable {n m s k₁ k₂ d t : ℕ} {M : Machine n s} {A : Active n s}
    {T : View s → Word m → ℝ} {f : V n → Word m} {ε : ℝ}

/-- Expected stopped test gain weighted by the current active masses. -/
@[expose] def reward (M : Machine n s) (h : ℕ) (T : View s → Word m → ℝ)
    (f : V n → Word m) (t : ℕ) (A : Active n s) : ℝ :=
  ∑ v, ∑ x, A v x * M.stopped h (fun y z => gain T y (f z)) t v x

theorem last (v : State s) (h : ℕ) : M.stop h 0 v := by
  refine ⟨0,?_⟩
  simp only [suffix,walk,ite_true]
  exact one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (by norm_num)) |>.trans
    (by norm_num)

theorem every_layer (hf : Strong k₁ k₂ ε f) (ht : BoundedTest T)
    (he : 0 ≤ ε) (hd : 1 ≤ d) (ha : ∀ v x, 0 ≤ A v x)
    (hm : mass A ≤ 1) (hc : M.capped t A (1 / 2^(k₁+k₂+2*d-1)))
    (hs : ∀ v y, (∑ x, A v x) * M.suffix t v y ≤ 2 / 2^(k₂+d)) :
    M.reward (k₂+d) T f t A ≤ mass A * ε + (t+1:ℝ)*(2:ℝ)^s * (2 / 2^d) := by
  have cnt : ∑ _ : State s, (2:ℝ)/2^d = 2^s * (2/2^d) := by
    simp [State]
  induction t generalizing A with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul]
    rw [reward,mass, sum_mul,← cnt,← sum_add_distrib]
    exact sum_le_sum fun v _ => stop_budget hf ht he hd (ha v) (last ..) (hs v)
      (M.capped_point ha hc v)
  | succ t ih =>
    let B := M.forward (k₂+d) t A
    have next : M.reward (k₂+d) T f t B ≤ mass B * ε + (t+1:ℝ)*2^s*(2/2^d) :=
      ih (M.forward_nn ha) ((M.mass_le ha).trans hm) (M.capped_forward ha hc)
        (arrived ha hm)
    let S := M.stopped (k₂+d) (fun y z => gain T y (f z))
    have move : M.reward (k₂+d) T f (t+1) A ≤
        mass A * ε + 2^s * (2/2^d) + (M.reward (k₂+d) T f t B - mass B * ε) := by
      unfold B reward
      rw [M.step (k₂+d) t A (S t), M.mass_forward]
      rw [mass,sum_mul,← cnt,sum_mul,← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib]
      refine sum_le_sum fun v _ => ?_
      by_cases hv : M.stop (k₂+d) (t+1) v
      · rw [ite_eq_left hv, ite_eq_left hv, zero_mul, sub_zero, add_zero]
        exact stop_budget hf ht he hd (ha v) hv (hs v) (M.capped_point ha hc v)
      · simp only [stopped,ite_eq_right hv,S]
        linarith only [show (0:ℝ) ≤ 2/2^d by positivity]
    rw [Nat.cast_succ]
    linarith only [move,next]

end PolylogExtractors.Cuts.Machine

end

/-! ## The stochastic cut with explicit dyadic bounds -/

section

open Classical Finset

namespace PolylogExtractors.Cuts

open Machine

theorem generator {n k₁ k₂ m b : ℕ} {f : V n → Word m}
    (hf : Strong k₁ k₂ (1/(2:ℝ)^(b+2)) f) (hn : 1 ≤ n) :
    Generator k₁ k₂ b f := by
  cases n with
  | zero => omega
  | succ t =>
    intro s M d hc T ht
    have hd : 2 ≤ d := by unfold d; omega
    have hs := M.root_early hd hc
    let A := M.forward (k₂+d) t M.start
    have hm : mass A ≤ 1 := (M.mass_le M.start_nn).trans_eq M.start_mass
    have hh : M.reward (k₂+d) T f t A ≤
        mass A * (1/2^(b+2)) + (t+1:ℝ)*2^s*(2/2^d) :=
      every_layer hf ht (by positivity) (by omega) (M.forward_nn M.start_nn) hm
        (M.capped_forward M.start_nn (M.start_capped hc))
        (arrived M.start_nn M.start_mass.le)
    have e : M.stopped (k₂+d) (fun y x => gain T y (f x)) (t+1) M.root 0 =
        M.reward (k₂+d) T f t A := by
      unfold reward A
      rw [M.step]
      rw [stopped,ite_eq_right hs]
      symm
      suffices ∀ U : State s → V (t+1) → ℝ,
          (∑ v, if M.stop (k₂+d) (t+1) v then 0 else ∑ x, M.start v x * U v x) =
            U M.root 0 from this _
      intro U
      simp [Machine.start,ite_and]
      rw [sum_eq_single_of_mem M.root (mem_univ _)]
      · simp [hs]
      · intro w _ hw
        simp [hw]
    have c : (t+1:ℝ)*2^s*(2/2^d) ≤ 1/2^(b+2) := by
      simpa only [Nat.cast_succ, d] using Machine.all_cost (n := t+1) (s := s) (b := b)
    refine e.le.trans (hh.trans ((add_le_add (mul_le_of_le_one_left
      (by positivity) hm) c).trans_eq ?_))
    rw [show b+2 = b+1+1 by omega, pow_succ (2:ℝ) (b+1)]
    ring

end PolylogExtractors.Cuts

end
