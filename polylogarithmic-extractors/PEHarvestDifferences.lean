module

public import PEHarvestRank

public section
noncomputable section

/-! # The two signs of the agreement test -/

section

namespace PolylogExtractors.Harvest
open Classical Finset Maximum

variable {n m u : ℕ} {p : Goal} {mode : Mode} {ε : ℝ}

theorem score {F : Word p.n × Word p.n → Word m}
    (hf : Highest.secure p.toContext mode ε F)
    {μ ν : Word p.n → ℝ} (hμ : Source μ p.k₁) (hν : Source ν p.k₂)
    {A : Word p.n → Word p.n → Word p.u} (ha : Observed A p.ρ)
    (T : Word p.u → Word m → ℝ) (h : ∀ r z, 0 ≤ T r z ∧ T r z ≤ 1) :
    |TV.score μ ν (fun _ _ => 1) A (fun x y => F (read mode x y)) T| ≤ ε := by
  have e := hf μ ν A hμ hν ha
  have bound (U : Word p.u → Word m → ℝ) (t : ∀ r z, 0 ≤ U r z ∧ U r z ≤ 1) :
      TV.score μ ν (fun _ _ => 1) A (fun x y => F (read mode x y)) U ≤ ε := by
    cases mode with
    | false => exact (TV.bounded t).trans e
    | true =>
      refine le_trans ?_ e.1
      exact TV.bounded (keep := fun x y => (y, A x y)) (T := fun r => U r.2)
        (fun r => t r.2)
  refine abs_le.mpr ⟨?_, bound T h⟩
  rw [neg_le]
  have c := bound (fun r z => 1 - T r z)
    (fun r z => ⟨sub_nonneg.mpr (h r z).2, sub_le_self _ (h r z).1⟩)
  have eq (a b : ℝ) : 1 - a - (1 - b) = -(a - b) := by ring
  simpa only [TV.score, Avg.sub, Avg.const, eq, mul_neg, sum_neg_distrib] using c

/-- Against a fresh uniform output, either prediction is correct half the time. -/
private theorem uniform_agreement {B : Word m → Prop} (hB : BalancedPredicate B)
    (P : Prop) [Decidable P] :
    avg (fun z => if P ↔ B z then (1 : ℝ) else 0) = 1/2 := by
  unfold BalancedPredicate at hB
  by_cases h : P
  · simpa only [h, true_iff] using hB
  have e (z : Word m) :
      (if P ↔ B z then (1 : ℝ) else 0) = 1 - (if B z then 1 else 0) := by
    by_cases b : B z <;> simp [h, b]
  simp only [e, Avg.sub, Avg.const, hB]
  norm_num

theorem agreement (hu : p.u = 1) {F : Word p.n × Word p.n → Word m}
    (hf : withError (raised p) mode F) {B : Word m → Prop} (hB : BalancedPredicate B)
    (μ ν : Word p.n → ℝ) (hμ : Source μ p.k₁) (hν : Source ν p.k₂)
    (G : Word p.n → Word p.n → Prop) (hg : Low (fun x y => sign (G x y)) p.ρ)
    (ε : ℝ) (he : 0 ≤ ε) (hr : (2:ℝ)^(p.r+2)*ε^2 = 1) :
    |(∑ x, ∑ y, μ x * ν y * (if G x y ↔ B (F (read mode x y)) then 1 else 0)) - 1/2| ≤ ε := by
  obtain ⟨A, ha, decode⟩ := question hu G hg
  let T : Word p.u → Word m → ℝ := fun r z => if r = 0 ↔ B z then 1 else 0
  have ht (r z) : 0 ≤ T r z ∧ T r z ≤ 1 := by unfold T; split <;> simp
  have mean (r) : avg (T r) = 1/2 := uniform_agreement hB (r = 0)
  have hit (x y z) : T (A x y) z = if G x y ↔ B z then 1 else 0 := by
    simp only [T, decode]
  have e := score (p:=raised p) (hf ε he hr) hμ hν ha T ht
  simpa only [TV.score, mul_one, mean, hit, mul_sub, sum_sub_distrib, ← sum_mul,
    ← mul_sum, hμ.2.1, hν.2.1, one_mul] using e

end PolylogExtractors.Harvest

end

/-! ## Extending a predictor from a chosen submatrix -/

section

namespace PolylogExtractors.Harvest
open Classical Finset Maximum

variable {m : ℕ} {p : Goal} {mode : Mode}

theorem attainable (r : ℕ) (hr : 2 ≤ r) :
    ∃ e : ℝ, 0 ≤ e ∧ (2:ℝ)^(r+2)*e^2 = 1 ∧ e ≤ 1/4 := by
  refine ⟨Real.sqrt (1/(2:ℝ)^(r+2)),Real.sqrt_nonneg _,?_,?_⟩
  · rw [Real.sq_sqrt (by positivity)]
    exact mul_one_div_cancel (by positivity)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by norm_num,?_⟩
  refine (one_div_le_one_div_of_le (by norm_num)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 4 ≤ r+2 by omega))).trans ?_
  norm_num

theorem predicates (hu : p.u = 1) (hr : 2 ≤ p.r) (hm : 1 ≤ m)
    {F : Word p.n × Word p.n → Word m} (hf : withError (raised p) mode F) :
    Predicates p mode F := by
  refine ⟨hm, ?_⟩
  intro B hB target
  have win := agreement hu hf hB
  refine ⟨win, ?_⟩
  intro X Y low
  let G := fun x y => target (X (Function.invFun X x)) (Y (Function.invFun Y y))
  have hg : Low (fun x y => sign (G x y)) p.ρ :=
    low.pre (Function.invFun X) (Function.invFun Y)
  obtain ⟨ε,hε,hs,hb⟩ := attainable p.r hr
  have e := win _ _ (Ordered.image_source X X.injective le_rfl)
    (Ordered.image_source Y Y.injective le_rfl) G hg ε hε hs
  rw [Ordered.pull2 X Y (fun x y => if G x y ↔ target x y then 1 else 0)] at e
  have perfect (i j) : G (X i) (Y j) = target (X i) (Y j) := by
    unfold G
    rw [Function.leftInverse_invFun X.injective i, Function.leftInverse_invFun Y.injective j]
  simp only [perfect, iff_self, ↓reduceIte, Avg.const] at e
  have h := e.trans hb
  norm_num at h

end PolylogExtractors.Harvest

end

/-! ## Uniform prediction and rank consequences for each balanced predicate -/

section

namespace PolylogExtractors.Harvest
open Classical Finset Maximum

variable {A : ℕ}

theorem predictions (h : Ordinary A) : Predictions A := by
  obtain ⟨C,hC,run⟩ := h
  refine ⟨1089*C,by omega,?_⟩
  intro m
  obtain ⟨g,hg,pg⟩ := run m
  let T := fun p : Goal => p.standard A (1089*C) m ∧ p.u = 1 ∧ 2 ≤ p.r
  let up : Subtype T → Cases A C m := fun i => ⟨raised i.val,allowance i.property.1⟩
  refine ⟨fun i => g (up i),?_,?_⟩
  · intro i
    have d := (hg (up i)).2
    refine ⟨original d,predicates i.property.2.1 i.property.2.2 ?_ d⟩
    have k : i.val.u + i.val.r + 24 ≤ min i.val.k₁ i.val.k₂ := (hg (up i)).1
    unfold Context.length
    cases m <;> simp only [Context.available,cond] <;> omega
  have f := inputs (by omega : 2 ≤ 1089*C) (m:=m) (A:=A) (T:=T) (fun _ h => h.1)
  let π : Inputs T → Calls (fun i : Cases A C m => i.val.n) := fun x => ⟨up x.1, x.2⟩
  refine pg.runComputed π (Bounded.self _) 8 ?_ ?_
  · intro j
    match j with
    | 0 => exact f.n
    | 1 => exact f.x
    | 2 => exact f.y
    | 3 => exact f.u
    | 4 => exact (Program.const 32).mul (f.rho.add (.const 1))
    | 5 => exact f.r
    | 6 => exact word₁
    | 7 => exact word₂
    | _+8 => exact .const 0
  intro x j hj
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le' hj
  rfl

end PolylogExtractors.Harvest

end

/-! ## Negligible prediction advantage for every fixed depth and size exponent -/

section

namespace PolylogExtractors.Harvest.Scale
open Classical Finset Maximum

variable {d a K C A : ℕ}

theorem hierarchy (h : Ordinary A) (hd : 1 ≤ d) (ha : 1 ≤ a) :
    ∃ K C n₀ : ℕ, 1 ≤ K ∧ 1 ≤ C ∧
      (∀ n : ℕ, n₀ ≤ n → price C K * scale n ^ power d a ≤ n) ∧
      ∀ m : Mode,
        Construct (fun i : Instance d a K C => i.n)
          (fun i => i.goal.length m i.goal.r) (fun i => i.goal.data)
          (fun i F => withError i.goal m F ∧ Predicates i.goal m F ∧
            CircuitBound d a i.goal m F) := by
  obtain ⟨K,hK,formula⟩ := Question.circuits d hd
  obtain ⟨C,hC,run⟩ := predictions h
  obtain ⟨n₀,_,e⟩ := eventual (price C K) (power d a)
  refine ⟨K,C,n₀,hK,hC,e,?_⟩
  intro m
  obtain ⟨F,hf,pf⟩ := run m
  let t : Instance d a K C → PredictionCases A C m := fun i =>
    ⟨i.goal,eligible A m hC i.hn i.hx i.hy i.fit⟩
  refine ⟨fun i => F (t i),?_,?_⟩
  · intro i
    have g : Predicates i.goal m (F (t i)) := (hf (t i)).2
    refine ⟨(hf (t i)).1,g,?_⟩
    intro B hB μ ν hx hy L hl he G u
    have hr := (formula _ L hl G u).mono (rank_bound K d i.hn ha he)
    exact (g.2 B hB).1 μ ν hx hy G hr _ (by positivity)
      (dyadic (b:=bits i.n) (by have := (bits_bounds i.hn).1;omega))
  exact pf.lift (fun z : Calls (fun i : Instance d a K C => i.n) => ⟨t z.1,z.2⟩)
    0 (.self _) (fun _ _ => rfl)

end PolylogExtractors.Harvest.Scale

end

/-! ## Entropy accounting with a bounded-space source -/

section

namespace PolylogExtractors.Harvest.Scale
open Classical Finset Maximum

variable {A C n k l s K : ℕ}

theorem generator_window (A : ℕ) (hc : 1 ≤ C) (hn : 2 ≤ n) (hK : K ≤ n)
    (room : cost C n ≤ K+1-2*delay n s (bits n)-cost C n) :
    let k := K+1-2*delay n s (bits n)-cost C n
    Admit A C (view n k (cost C n) (bits n)) ∧
    k + cost C n + 2*delay n s (bits n) - 1 = K ∧
    K ≤ (k-(2*bits n+2)) + 2*s + (2*C+13)*scale n ^ 6 := by
  intro k
  have h : 1 ≤ cost C n := Nat.mul_pos (Nat.mul_pos (by decide) hc) (Nat.pow_pos (ones n).1)
  have he : 1 ≤ delay n s (bits n) := by unfold delay;omega
  have hk : k+cost C n+2*delay n s (bits n) = K+1 := by unfold k;omega
  refine ⟨logarithmic A hc hn room le_rfl (by omega),by omega,?_⟩
  have a := (ones n).2.1.trans (ones n).2.2
  have b := (bits_bounds hn).2.trans (ones n).2.2
  have d : Nat.clog 2 n ≤ scale n ^ 6 :=
    (Nat.clog_mono_right 2 (show n ≤ 2*n by omega)).trans ((Nat.le_add_left _ _).trans a)
  have := (ones n).1.trans a
  rw [Nat.add_mul]
  unfold delay cost at hk
  omega

/-- Entropy cost per bit of accuracy when n ≤ 2qk. -/
abbrev divisor (A C q : ℕ) := 8*C*(2*q)^A

theorem rate_charge (A : ℕ) (hc : 1 ≤ C) {q b : ℕ}
    (hq : 1 ≤ q) (hn : n ≤ 2*q*k) (hb : scale n ≤ b)
    (pay : divisor A C q * b ≤ k) :
    sufficient A n k 0 (C * (scale n + b)) := by
  have h : 1 ≤ divisor A C q := Nat.mul_pos (Nat.mul_pos (by decide) hc)
    (Nat.pow_pos (by omega))
  refine ⟨((ones n).1.trans hb).trans ((Nat.le_mul_of_pos_left _ h).trans pay),.inr ?_⟩
  rw [zero_add,one_pow,mul_one]
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left C (show scale n+b ≤ 8*b by omega))
    (Nat.pow_le_pow_left hn A)).trans ?_
  rw [show C*(8*b)*(2*q*k)^A = divisor A C q * b * k^A by unfold divisor;rw [mul_pow];ring]
  exact Nat.mul_le_mul_right _ pay

end PolylogExtractors.Harvest.Scale

end

/-! ## Exponential accuracy from a fixed surplus above twice the space -/

section

namespace PolylogExtractors.Harvest.Scale
open Classical Finset Maximum

/-- Write the fixed positive surplus as at least 1/U. Both extraction thresholds
and the error exponent are floors of fixed positive fractions of n. -/
theorem linear_window (A : ℕ) {C U : ℕ} (hc : 1 ≤ C) (hu : 1 ≤ U) :
    ∃ q v n₀ : ℕ, 1 ≤ q ∧ 1 ≤ v ∧ ∀ n s K : ℕ, n₀ ≤ n → n ≤ U*(K-2*s) →
      let k := n/q
      let b := n/v
      Admit A C (view n k k b) ∧
        k+k+2*delay n s b-1 ≤ K ∧ b ≤ k-(2*b+2) := by
  let q := 8*U
  let w := divisor A C q
  have hq : 1 ≤ q := by unfold q;omega
  have hw : 8 ≤ w := by
    exact (Nat.le_mul_of_pos_right 8 hc).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
  obtain ⟨n₀,h₀,a⟩ := eventual (q*w) 1
  refine ⟨q,q*w,n₀,hq,Nat.mul_pos hq (by omega),?_⟩
  intro n s K hn hs k b
  have hn' := h₀.trans hn
  have hb : scale n ≤ b := by
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos hq (by omega : 0 < w))).mpr
    simpa [Nat.mul_comm] using a n hn
  have hb' := (ones n).1.trans hb
  have hpay : w*b ≤ k := by
    unfold b k
    rw [←Nat.div_div_eq_div_mul]
    exact Nat.mul_div_le _ _
  have hk := (Nat.mul_le_mul_right b hw).trans hpay
  have low : q*k ≤ n := Nat.mul_div_le _ _
  have high : n ≤ 2*q*k := by
    have e : n < (k+1)*q :=
      (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self k)
    rw [Nat.succ_mul,Nat.mul_comm k] at e
    rw [Nat.mul_assoc]
    have := Nat.le_mul_of_pos_right q (by omega : 0 < k)
    omega
  have large : 8*k ≤ K-2*s := by
    apply Nat.le_of_mul_le_mul_left _ hu
    rw [Nat.mul_left_comm]
    exact (show 8*(U*k) = q*k by unfold q;exact (Nat.mul_assoc _ _ _).symm).le.trans
      (low.trans hs)
  have sms : k+k ≤ n := by
    have := (Nat.mul_le_mul_right k (show 2 ≤ q by unfold q;omega)).trans low
    omega
  have hd : Nat.clog 2 n ≤ b :=
    (Nat.clog_mono_right 2 (show n ≤ 2*n by omega)).trans ((Nat.le_add_left _ _).trans hb)
  refine ⟨⟨(by exact (show 1 ≤ n by omega)),hb',rfl,rfl,sms,?_⟩,by unfold delay;omega,by omega⟩
  change sufficient A n (min k k) 0 (C*(scale n+b))
  rw [min_self]
  exact rate_charge A hc hq high hb hpay

end PolylogExtractors.Harvest.Scale

end

/-! ## The binomial law and its conditioning on odd parity -/

section

namespace PolylogExtractors.Harvest.Parity
open Classical Finset

variable {H i : ℕ}

theorem fair (h : i ≤ 2*H) : original H i = Sampling.bin (2*H) (1/2) i := by
  rw [Sampling.bin,show 1-(1/2:ℝ) = 1/2 by norm_num,mul_assoc,
    ←pow_add, Nat.add_sub_of_le h,div_pow,one_pow,mul_one_div,original]

theorem total (H : ℕ) : ∑ i ∈ range (2*H+1), original H i = 1 := by
  unfold original
  simp only [div_eq_mul_inv,←sum_mul]
  rw [←div_eq_mul_inv,div_eq_iff (by positivity),one_mul]
  exact_mod_cast Nat.sum_range_choose (2*H)

theorem increment (H i : ℕ) :
    oddLaw H i - original H i = -((-1:ℝ)^i * original H i) := by
  by_cases h : Odd i
  · rw [oddLaw,ite_eq_left h,h.neg_one_pow]
    ring
  have hi : Even i := Nat.not_odd_iff_even.mp h
  rw [oddLaw,ite_eq_right h,hi.neg_one_pow,one_mul,zero_sub]

theorem reflection (h : i ≤ 2*H) : (-1:ℝ)^(2*H-i) = (-1)^i := by
  calc
    _ = (-1:ℝ)^(2*H-i)*(-1)^(2*i) := by rw [Even.neg_one_pow (even_two_mul i),mul_one]
    _ = _ := by rw [←pow_add,show 2*H-i+2*i = 2*H+i by omega,pow_add,
      Even.neg_one_pow (even_two_mul H),one_mul]

end PolylogExtractors.Harvest.Parity

end

/-! ## An alternating binomial sum against the deficit below a threshold -/

section

namespace PolylogExtractors.Harvest.Parity
open Classical Finset

theorem alternating (n m : ℕ) :
    ∑ i ∈ range (m+1), (-1:ℝ)^i * ((n+1).choose i : ℝ) =
      (-1:ℝ)^m * (n.choose m : ℝ) := by
  exact_mod_cast Int.alternating_sum_range_choose_eq_choose (n:=n) (m:=m)

theorem step (m : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (m+2), (((m+1:ℕ):ℝ)+1-i)*f i =
      (∑ i ∈ range (m+1), ((m:ℝ)+1-i)*f i) + ∑ i ∈ range (m+2), f i := by
  rw [sum_range_succ,sum_range_succ f,←add_assoc,←sum_add_distrib]
  congr 1
  · exact sum_congr rfl (fun _ _ => by rw [Nat.cast_succ];ring)
  ring

theorem ramp (n m : ℕ) :
    ∑ i ∈ range (m+1), ((m:ℝ)+1-i)*((-1:ℝ)^i*((n+2).choose i : ℝ)) =
      (-1:ℝ)^m * (n.choose m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [step m,ih,alternating (n+1) (m+1),Nat.choose_succ_succ,Nat.cast_add,pow_succ]
    ring

theorem half (H : ℕ) (h : 1 ≤ H) (he : Even H) :
    ∑ i ∈ range H, ((H:ℝ)-i)*((-1:ℝ)^i*((2*H).choose i : ℝ)) =
      -((H-1).centralBinom:ℝ) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' h
  have e : (-1:ℝ)^m = -1 := by
    have t := he.neg_one_pow (α:=ℝ)
    rw [pow_succ] at t
    exact neg_eq_iff_eq_neg.mp (by simpa only [mul_neg_one] using t)
  rw [show 2*(m+1) = 2*m+2 by omega,Nat.cast_succ,ramp (2*m) m,e]
  simp only [Nat.add_sub_cancel,Nat.centralBinom,neg_one_mul]

end PolylogExtractors.Harvest.Parity

end

/-! ## Matching all moments below order twice the mean -/

section

namespace PolylogExtractors.Harvest.Parity
open Classical Finset

variable {H j : ℕ}

theorem moments (hj : j < 2*H) :
    ∑ i ∈ range (2*H+1), oddLaw H i * (i:ℝ)^j =
    ∑ i ∈ range (2*H+1), original H i * (i:ℝ)^j := by
  have e := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R:=ℝ) hj) 0
  rw [fwdDiff_iter_eq_sum_shift] at e
  simp only [zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,
    zero_add,nsmul_eq_mul,mul_one,Pi.zero_apply] at e
  rw [← sub_eq_zero,← sum_sub_distrib]
  calc
    _ = (∑ i ∈ range (2*H+1), (-1:ℝ)^(2*H-i) * ((2*H).choose i : ℝ) * (i:ℝ)^j) *
        (-(1/2^(2*H))) := by
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      rw [←sub_mul,increment,reflection (Nat.le_of_lt_succ (mem_range.mp hi)),original]
      ring
    _ = 0 := by rw [e,zero_mul]

theorem mass (h : 1 ≤ H) : ∑ i ∈ range (2*H+1), oddLaw H i = 1 := by
  simpa only [pow_zero,mul_one,total] using moments (show 0 < 2*H by omega)

end PolylogExtractors.Harvest.Parity

end
