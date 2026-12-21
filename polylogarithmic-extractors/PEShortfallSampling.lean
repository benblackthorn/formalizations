module

public import PEShortfallBin

public section
noncomputable section

/-! # A quadratic bound for the one-sided error in a single draw -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

@[expose] def fee (z : ℝ) := 2*(1 + Real.sqrt z)

/-- A test has unit slopes and is constant above the threshold. -/
structure Stops (z : ℝ) (f : ℕ → ℝ) : Prop where
  down : ∀ i, 0 ≤ f i - f (i+1)
  unit : ∀ i, f i - f (i+1) ≤ 1
  stop : ∀ i : ℕ, z ≤ i → f i = f (i+1)

theorem stop_gap (z : ℝ) : Stops z (gap z) := by
  unfold gap pos
  constructor
  · intro i
    exact sub_nonneg.mpr (max_le_max (by push_cast; linarith) le_rfl)
  · intro i
    push_cast
    rcases le_total (z-i) 0 with u|u
    · rw [max_eq_right u]
      linarith only [le_max_right (z-((i:ℝ)+1)) 0]
    rw [max_eq_left u]
    linarith only [le_max_left (z-((i:ℝ)+1)) 0]
  intro i h
  rw [max_eq_right (by linarith),max_eq_right (by push_cast; linarith)]

theorem Stops.tick {z p : ℝ} {f : ℕ → ℝ} (h : Stops z f) (a : 0 ≤ p) (b : p ≤ 1) :
    Stops z (tick p f) := by
  have t (i : ℕ) := mul_nonneg (sub_nonneg.mpr b) (h.down i)
  have u (i : ℕ) := mul_nonneg a (h.down (i+1))
  unfold Shortfall.tick
  constructor
  · exact fun i => by linarith only [t i,u i]
  · exact fun i => by linarith only [mul_le_mul_of_nonneg_left (h.unit i) (sub_nonneg.mpr b),
      mul_le_mul_of_nonneg_left (h.unit (i+1)) a]
  intro i e
  rw [h.stop i e,h.stop (i+1) (by push_cast; linarith)]

theorem quadratic {z m : ℝ} (hz : 0 ≤ z) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (i : ℕ) (w : ℝ), 0 ≤ w → w ≤ 1 → (z ≤ i → w = 0) →
      ((m-i)*w) ≤ fee z + c*(((i:ℝ)-m)^2-m) := by
  let d := 1 + Real.sqrt z
  have hd : 0 < d := by unfold d; positivity
  have hu : 1 ≤ d := by unfold d; exact le_add_of_nonneg_right (Real.sqrt_nonneg _)
  change ∃ c : ℝ, 0 ≤ c ∧ ∀ (i : ℕ) (w : ℝ), 0 ≤ w → w ≤ 1 → (z ≤ i → w = 0) →
      ((m-i)*w) ≤ 2*d + c*(((i:ℝ)-m)^2-m)
  by_cases h : m ≤ 2*z+1
  · refine ⟨1/(2*d),by positivity,?_⟩
    intro i w a b _
    rw [one_div,inv_mul_eq_div,← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < 2*d)]
    have l : m ≤ 2*d^2 := h.trans (by unfold d; nlinarith [Real.sq_sqrt hz,Real.sqrt_nonneg z])
    have t : (w*d)^2 ≤ d^2 := pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left hd.le b) _
    linarith only [t,l,sq_nonneg (m-i-w*d),sq_nonneg d]
  have hm : 0 < m := by linarith
  refine ⟨2/m,by positivity,?_⟩
  intro i w a b missing
  rw [div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ hm]
  have lo := mul_le_mul_of_nonneg_right hu hm.le
  by_cases t : z ≤ i
  · rw [missing t]
    linarith only [lo,sq_nonneg ((i:ℝ)-m)]
  have hmi : 0 ≤ m-i := by linarith
  have key := mul_le_of_le_one_right hmi b
  linarith only [mul_le_mul_of_nonneg_right key hm.le,
    mul_nonneg hmi (show 0 ≤ m - 2*i by linarith),lo]

end PolylogExtractors.Shortfall

end

/-! ## Replacing one dependent indicator by a fresh Bernoulli variable -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Urn

variable {X : Type} [Fintype X] {A S : Finset X} {x : X}

theorem one_draw (A : Finset X) (hx : x ∉ S) {z : ℝ} (hz : 0 ≤ z)
    {f : ℕ → ℝ} (hf : Stops z f) :
    ((Fintype.card X:ℝ)-S.card) *
      (avg (fun π => tick (frac A) f (hits A S π)) -
       avg (fun π => f (hits A (insert x S) π))) ≤ fee z := by
  let p := frac A
  let j := (S.card:ℝ)
  let N := (Fintype.card X:ℝ)
  let g := fun i => f i - f (i+1)
  let H := hits A S
  have d (π : Equiv.Perm X) :
      tick p f (H π) - f (hits A (insert x S) π) =
        g (H π) * mark A (π x) - p*g (H π) := by
    rw [hits_insert A hx]
    unfold tick H g mark
    split <;> simp only [Nat.cast_zero,Nat.cast_one,Nat.add_zero] <;> ring
  have eq : (N-j) * (avg (fun π => tick p f (H π)) -
       avg (fun π => f (hits A (insert x S) π))) =
      avg (fun π => (j*p-H π)*g (H π)) := by
    rw [← Avg.sub,Avg.cong d,Avg.sub,Avg.cmul,mul_sub,outside_mass A hx g]
    have a := frac_mul A ((Nat.zero_le _).trans_lt (exposed hx))
    change N*p = (A.card:ℝ) at a
    rw [← a,← Avg.cmul,← Avg.cmul,← Avg.sub]
    exact Avg.cong fun π => by unfold H; ring
  refine le_trans (le_of_eq eq) ?_
  obtain ⟨c,hc,h⟩ := quadratic (m := j*p) hz
  refine le_trans (Avg.mono (fun π => h (H π) (g (H π)) (hf.down _) (hf.unit _)
    (fun r => sub_eq_zero.mpr (hf.stop _ r)))) ?_
  rw [Avg.add,Avg.cmul,Avg.sub,Avg.const,Avg.const]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr (variance A S)))

theorem insert_price (A : Finset X) (hx : x ∉ S)
    (h : 2*(insert x S).card ≤ Fintype.card X) {z : ℝ} (hz : 0 ≤ z)
    {f : ℕ → ℝ} (hf : Stops z f) :
    avg (fun π => tick (frac A) f (hits A S π)) -
      avg (fun π => f (hits A (insert x S) π)) ≤ 2*fee z/Fintype.card X := by
  rw [card_insert_of_notMem hx] at h
  have u : (0:ℝ) < Fintype.card X := by exact_mod_cast (show 0 < Fintype.card X by omega)
  have c : 2*(S.card:ℝ) ≤ Fintype.card X := by exact_mod_cast (show 2*S.card ≤ _ by omega)
  refine (le_div_iff₀ u).mpr ?_
  have step := one_draw A hx hz hf
  have lo : 0 ≤ fee z := by unfold fee; positivity
  generalize avg (fun π => tick (frac A) f (hits A S π)) -
      avg (fun π => f (hits A (insert x S) π)) = d at step ⊢
  rcases le_total d 0 with hd|hd
  · exact (mul_nonpos_of_nonpos_of_nonneg hd u.le).trans (by positivity)
  linarith only [step,mul_le_mul_of_nonneg_right c hd]

end PolylogExtractors.Shortfall

end

/-! ## The binomial comparison when the objects have distinct vertices -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Urn

variable {X : Type} [Fintype X] {A S : Finset X} {x : X}

theorem few (A S : Finset X) (h : 2*S.card ≤ Fintype.card X) {z : ℝ} (hz : 0 ≤ z)
    {f : ℕ → ℝ} (hf : Stops z f) :
    toss (frac A) S.card f ≤ avg (fun π => f (hits A S π)) +
      2*fee z*S.card/Fintype.card X := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [hits,toss_zero,Avg.const]
  | @insert x S hx ih =>
    have ht := h
    rw [card_insert_of_notMem hx] at h
    have hs : 2*S.card ≤ Fintype.card X := by omega
    have hN := (Nat.zero_le _).trans_lt (exposed hx)
    have prev := ih hs (hf.tick (frac_nn A) (frac_le A hN))
    have step := insert_price A hx ht hz hf
    rw [card_insert_of_notMem hx,toss_succ,Nat.cast_succ,mul_add,mul_one,add_div]
    linarith only [prev,step]

theorem shuffled (A S : Finset X) (z : ℝ) :
    avg (fun π => gap z (hits A S π)) = bill A.card z (mark S) := by
  rw [bill,← Urn.marginal A,← Avg.reindex (Equiv.inv (Equiv.Perm X))
    (fun π => gap z (hits A S π))]
  apply Avg.cong
  intro π
  have e (x : X) : mark A ((Equiv.inv (Equiv.Perm X) π) x) =
      mark (A.map π.toEmbedding) x := by
    have m : π.symm x ∈ A ↔ x ∈ A.map π.toEmbedding := by
      simp only [mem_map,Equiv.toEmbedding_apply,← Equiv.eq_symm_apply]
      simp
    change mark A (π.symm x) = _
    simp only [mark,m]
  simp only [hits,gap,e,mark_sum,inter_comm S]

end PolylogExtractors.Shortfall

end

/-! ## A binomial count compared to its mean -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

theorem toss_sub (p : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    toss p n (fun i => f i - g i) = toss p n f - toss p n g := by
  simp only [toss,sub_mul,sum_sub_distrib]

theorem toss_mul (p : ℝ) (n : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    toss p n (fun i => f i * c) = toss p n f * c := by
  rw [mul_comm _ c,← toss_scale]
  exact congrArg _ (funext fun _ => mul_comm _ _)

theorem toss_const (p : ℝ) (n : ℕ) (c : ℝ) :
    toss p n (fun _ => c) = c := by
  induction n with
  | zero => exact toss_zero _ _
  | succ n ih => rw [toss_step,ih]; ring

theorem toss_mean (p : ℝ) (n : ℕ) :
    toss p n (fun i => (i:ℝ)) = n*p := by
  induction n with
  | zero => simp [toss_zero]
  | succ n ih =>
    rw [toss_step]
    simp only [Nat.cast_add,Nat.cast_one,toss_add,ih,toss_const]
    ring

theorem toss_sq (p : ℝ) (n : ℕ) :
    toss p n (fun i => (i:ℝ)^2) = (n*p)^2 + n*p*(1-p) := by
  induction n with
  | zero => simp [toss_zero]
  | succ n ih =>
    rw [toss_step]
    have e (i : ℕ) : ((i+1:ℕ):ℝ)^2 = (i:ℝ)^2 + 2*i + 1 := by push_cast; ring
    simp only [e,toss_add,ih,toss_scale,toss_mean,toss_const]
    rw [Nat.cast_succ]
    ring

theorem toss_var {p : ℝ} (a : 0 ≤ p) (n : ℕ) :
    toss p n (fun i => ((i:ℝ)-n*p)^2) ≤ n*p := by
  simp only [sub_sq,mul_assoc,toss_add,toss_sub,toss_scale,toss_mul,toss_const,
    toss_mean,toss_sq]
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (mul_nonneg a a)]

theorem toss_gap {p z : ℝ} (a : 0 ≤ p) (b : p ≤ 1) (n : ℕ) (hz : 0 ≤ z) :
    toss p n (gap z) ≤ pos (z-n*p) + fee z := by
  obtain ⟨c,hc,h⟩ := quadratic (m := n*p) hz
  have l (i : ℕ) :
      gap z i ≤ pos (z-n*p) + (fee z + c*(((i:ℝ)-n*p)^2-n*p)) := by
    by_cases t : z ≤ i
    · rw [gap,pos,max_eq_right (by linarith)]
      have v := h i 0 le_rfl zero_le_one (fun _ => rfl)
      linarith only [v,show 0 ≤ pos (z-n*p) from le_max_right _ _]
    rw [gap,pos,max_eq_left (by linarith)]
    have v := h i 1 zero_le_one le_rfl (fun e => (t e).elim)
    linarith only [v,show z-n*p ≤ pos (z-n*p) from le_max_left _ _]
  refine (toss_mono a b _ l).trans ?_
  rw [toss_add,toss_add,toss_scale,toss_sub,toss_const,toss_const,toss_const]
  exact add_le_add le_rfl (add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos hc (sub_nonpos.mpr (toss_var a n))))

end PolylogExtractors.Shortfall

end

/-! ## Sampling vertices carrying arbitrary numbers of objects -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Urn

variable {X : Type} [Fintype X] {A S : Finset X} {x : X}

theorem draw_mean (A : Finset X) (a : X → ℕ) :
    avg (fun π : Equiv.Perm X => ((∑ x ∈ A, a (π x):ℕ):ℝ)) =
      ((∑ x, a x:ℕ):ℝ)*frac A := by
  have e (π : Equiv.Perm X) :
      ∑ x ∈ A, a (π x) =
        ∑ x : X, mark A ((Equiv.inv (Equiv.Perm X) π) x) * a x := by
    rw [← Equiv.sum_comp π (fun x => mark A ((Equiv.inv (Equiv.Perm X) π) x) * a x)]
    change _ = ∑ x : X, mark A (π.symm (π x)) * a (π x)
    simp [mark,ite_mul]
  simp only [e,Nat.cast_sum,Nat.cast_mul,Avg.sum]
  rw [sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [Avg.mulc,Avg.reindex (Equiv.inv (Equiv.Perm X))
    (fun π => (mark A (π x):ℝ)),mark_mean,mul_comm]

theorem bill_floor (A : Finset X) (a : X → ℕ) (z : ℝ) :
    pos (z-((∑ x, a x:ℕ):ℝ)*frac A) ≤ bill A.card z a := by
  rw [bill,← Urn.marginal A,← draw_mean A a]
  apply max_le
  · conv_lhs => lhs; rw [← Avg.const (X := Equiv.Perm X) z]
    rw [← Avg.sub]
    exact Avg.mono fun π => by simp only [sum_map,Equiv.toEmbedding_apply]; exact le_max_left _ _
  exact Avg.nonneg fun _ => le_max_right _ _

theorem distinct_le (A : Finset X) (a : X → ℕ) {z : ℝ} (hz : 0 ≤ z)
    (h : 2*(∑ x, a x) ≤ Fintype.card X) :
    toss (frac A) (∑ x, a x) (gap z) ≤ bill A.card z a +
      2*fee z*((∑ x, a x:ℕ):ℝ)/Fintype.card X := by
  by_cases b : ∀ x, a x ≤ 1
  · have e : a = mark (used a) := by
      funext x
      have := b x
      simp only [mark,mem_used]
      split <;> omega
    rw [e,mark_sum,univ_inter] at h ⊢
    rw [← shuffled]
    exact few _ _ h hz (stop_gap z)
  push Not at b
  obtain ⟨x,hx⟩ := b
  have c : ∃ y, a y = 0 := by
    by_contra! t
    have j : ∑ _z : X, 1 ≤ ∑ z, a z :=
      sum_le_sum fun z _ => Nat.one_le_iff_ne_zero.mpr (t z)
    have := Fintype.card_pos_iff.mpr (show Nonempty X from ⟨x⟩)
    simp only [sum_const,card_univ,smul_eq_mul,mul_one] at j
    omega
  obtain ⟨y,hy⟩ := c
  obtain ⟨g,w,p,m⟩ := progress hx hy A.card z
  rw [← w] at h ⊢
  exact (distinct_le A g hz h).trans (add_le_add_left m _)
termination_by Fintype.card X - (used a).card
decreasing_by
  have := (used g).card_le_univ
  omega

end PolylogExtractors.Shortfall

end

/-! ## Sampling without replacement on the vertices of a multiset -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Urn

/-- Holding the target fixed, independent marks on the objects can only
increase the expected deficit by the displayed correction. -/
theorem sample {X : Type} [Fintype X] {s : ℕ} (N : 0 < Fintype.card X)
    (n : s ≤ Fintype.card X) (a : X → ℕ) {z : ℝ} (hz : 0 ≤ z) :
    toss ((s:ℝ)/Fintype.card X) (∑ x, a x) (gap z) ≤
      bill s z a + 4*(1+Real.sqrt z)*((∑ x, a x:ℕ):ℝ)/Fintype.card X := by
  obtain ⟨A,_,e⟩ := exists_subset_card_eq
    (show s ≤ (univ : Finset X).card by rwa [card_univ])
  subst s
  by_cases h : 2*(∑ x, a x) ≤ Fintype.card X
  · simpa only [frac,fee,← mul_assoc,show (2:ℝ)*2 = 4 by norm_num] using distinct_le A a hz h
  refine (toss_gap (frac_nn A) (frac_le A N) _ hz).trans
    (add_le_add (bill_floor A a z) ?_)
  rw [le_div_iff₀ (by exact_mod_cast N : (0:ℝ) < Fintype.card X)]
  have lo : (Fintype.card X:ℝ) ≤ 2*((∑ x, a x:ℕ):ℝ) :=
    by exact_mod_cast (Nat.le_of_not_ge h)
  unfold fee
  linarith only [mul_le_mul_of_nonneg_left lo (show 0 ≤ 1+Real.sqrt z by positivity)]

theorem sample_set {X : Type} [Fintype X] (N : 0 < Fintype.card X)
    (A : Finset X) (a : X → ℕ) {z : ℝ} (hz : 0 ≤ z) :
    toss (frac A) (∑ x, a x) (gap z) ≤
      avg (fun π : Equiv.Perm X => gap z (∑ x ∈ A, a (π x))) +
        4*(1+Real.sqrt z)*((∑ x, a x:ℕ):ℝ)/Fintype.card X := by
  have h := sample N A.card_le_univ a hz
  rw [bill,← Urn.marginal A] at h
  simpa only [sum_map,Equiv.toEmbedding_apply,frac,gap] using h

end PolylogExtractors.Shortfall

end
