module

public import PEMarksCost

public section
noncomputable section

/-! # The discrete supporting inequality at the common total -/

section

open Classical

namespace PolylogExtractors

namespace Urn

open Finset

variable {X : Type} [Fintype X] {s t i n R B j : ℕ} {μ : ℝ}

theorem slope_aux (f : ℕ → ℝ) (v : ∀ k, k+2 ≤ n → f (k+1)+f (k+1) ≤ f k+f (k+2))
    (l : i ≤ j) (b : j < n) : f (i+1)-f i ≤ f (j+1)-f j := by
  induction j, l using Nat.le_induction with
  | base => exact le_rfl
  | succ j l ih =>
    have u := v j b
    exact (ih (by omega)).trans (by linarith)

theorem support_aux (f : ℕ → ℝ) (v : ∀ k, k+2 ≤ n → f (k+1)+f (k+1) ≤ f k+f (k+2))
    (h : R < n) (b : t ≤ n) :
    f R + ((t:ℝ)-R)*(f (R+1)-f R) ≤ f t := by
  let g := fun i : ℕ => f i - (i:ℝ)*(f (R+1)-f R)
  have z : g R ≤ g t := by
    rcases le_total R t with a|a
    · induction t, a using Nat.le_induction with
      | base => exact le_rfl
      | succ j l ih =>
        refine (ih (by omega)).trans ?_
        dsimp only [g]
        rw [Nat.cast_succ]
        linarith only [slope_aux f v l b]
    · suffices ∀ (i j : ℕ), i ≤ j → j ≤ R → g j ≤ g i from this _ _ a le_rfl
      intro i j l
      induction j, l using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j l ih =>
        intro c
        refine le_trans ?_ (ih (by omega))
        dsimp only [g]
        rw [Nat.cast_succ]
        linarith only [slope_aux f v (show j ≤ R by omega) h]
  unfold g at z
  linarith

end Urn
end PolylogExtractors

end

/-! ## Move one occurrence from a repeated row to an unused row -/

section

open Classical

namespace PolylogExtractors

namespace Urn

open Finset

variable {X : Type} [Fintype X] {s t i n R B j : ℕ} {μ : ℝ}

theorem reassign (a : X → ℕ) (π : Equiv.Perm X) (s : ℕ) (μ : ℝ) :
    bill s μ (fun x => a (π x)) = bill s μ a := by
  unfold bill trial
  conv_rhs =>
    rw [← sum_perm _ _ π]
    simp only [sum_map,Equiv.toEmbedding_apply]

variable [DecidableEq X] {x y : X}

/-- Put two specified loads on top of a background. -/
@[expose] def place (b : X → ℕ) (x y : X) (m l : ℕ) (z : X) : ℕ :=
  b z + (if z = x then m else 0) + (if z = y then l else 0)

omit [Fintype X] in
theorem place_sum (b : X → ℕ) (A : Finset X) (x y : X) (m l : ℕ) :
    ∑ z ∈ A, place b x y m l z =
      (∑ z ∈ A, b z) + (if x ∈ A then m else 0) + (if y ∈ A then l else 0) := by
  simp [place,sum_add_distrib]

theorem reflected {b : X → ℕ} (hx : b x = 0) (hy : b y = 0)
    (m l s : ℕ) (μ : ℝ) : bill s μ (place b x y m l) = bill s μ (place b y x m l) := by
  rw [← reassign _ (Equiv.swap x y)]
  congr 1
  funext z
  by_cases p : z = x
  · simp [p,hx,hy,place,eq_comm]
  by_cases q : z = y
  · simp [q,hx,hy,place,eq_comm]
  simp [Equiv.swap_apply_of_ne_of_ne p q,p,q,place]

theorem step {b : X → ℕ} (hx : b x = 0) (hy : b y = 0)
    (m s : ℕ) (μ : ℝ) : bill s μ (place b x y m 1) ≤ bill s μ (place b x y (m+1) 0) := by
  suffices bill s μ (place b x y m 1) + bill s μ (place b y x m 1) ≤
      bill s μ (place b x y (m+1) 0) + bill s μ (place b y x (m+1) 0) by
    rw [← reflected hx hy,← reflected hx hy (m+1)] at this
    linarith only [this]
  apply bill_add
  intro A _
  have v := cross (μ-((∑ z ∈ A, b z : ℕ):ℝ)) m 1 (by positivity) (by norm_num)
  rw [Nat.cast_sum] at v
  by_cases a : x ∈ A <;> by_cases g : y ∈ A <;>
    simp [place_sum,a,g,← sub_sub] <;> linarith only [v]

/-- The occupied rows. -/
@[expose] def used (f : X → ℕ) := Mosaic.Joint.positiveSet f

omit [DecidableEq X] in
theorem mem_used {f : X → ℕ} : x ∈ used f ↔ 0 < f x := by simp [used,Mosaic.Joint.positiveSet]

theorem progress {f : X → ℕ} (a : 2 ≤ f x) (c : f y = 0) (s : ℕ) (μ : ℝ) :
    ∃ g : X → ℕ, (∑ z, g z) = ∑ z, f z ∧ (used f).card < (used g).card ∧
      bill s μ g ≤ bill s μ f := by
  let b := fun z => if z = x then 0 else f z
  let m := f x-1
  have hx : b x = 0 := by simp [b]
  have hy : b y = 0 := by simp [b,c]
  have v : f = place b x y (m+1) 0 := by
    funext z
    by_cases e : z = x
    · simp [place,e,hx,m,Nat.sub_add_cancel (show 1 ≤ f x by omega)]
    simp [place,b,e]
  refine ⟨place b x y m 1,?_,?_,?_⟩
  · conv_rhs => rw [v]
    simp [place_sum,add_assoc]
  · apply card_lt_card
    constructor
    · intro z h
      rw [mem_used] at h ⊢
      by_cases r : z = x
      · simp [r,place,hx,m]
        omega
      have e : 0 < b z := by simp [b,r,h]
      exact lt_of_lt_of_le e (by unfold place; omega)
    · intro u
      have t : y ∈ used (place b x y m 1) := mem_used.mpr (by simp [place])
      have q := mem_used.mp (u t)
      omega
  · conv_rhs => rw [v]
    exact step hx hy _ _ _

end Urn
end PolylogExtractors

end

/-! ## Exchangeable indicators for a sample of prescribed size -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Urn

variable {X : Type} [Fintype X] {A S : Finset X} {x y : X}

@[expose] def frac (A : Finset X) : ℝ := A.card / (Fintype.card X : ℝ)

@[expose] def hits (A S : Finset X) (π : Equiv.Perm X) : ℕ := ∑ z ∈ S, mark A (π z)

theorem charge (A : Finset X) (π : Equiv.Perm X) :
    (∑ z : X, (mark A (π z) : ℝ)) = A.card := by
  rw [← Nat.cast_sum,Equiv.sum_comp π (mark A),mark_sum,univ_inter]

theorem exchange (A : Finset X) (hx : x ∉ S) (hy : y ∉ S) (f : ℕ → ℝ) :
    avg (fun π : Equiv.Perm X => f (hits A S π) * mark A (π y)) =
      avg (fun π : Equiv.Perm X => f (hits A S π) * mark A (π x)) := by
  rw [← Avg.reindex (Equiv.mulRight (Equiv.swap x y))
    (fun π : Equiv.Perm X => f (hits A S π) * mark A (π x))]
  refine Avg.cong fun π => ?_
  have e : hits A S (π * Equiv.swap x y) = hits A S π := by
    exact sum_congr rfl fun z hz => by
      rw [Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne
        (show z ≠ x by rintro rfl; contradiction) (show z ≠ y by rintro rfl; contradiction)]
  change _ = f (hits A S (π * Equiv.swap x y)) * (mark A ((π * Equiv.swap x y) x) : ℝ)
  rw [e,Equiv.Perm.mul_apply,Equiv.swap_apply_left]

theorem outside_mass (A : Finset X) (hx : x ∉ S) (f : ℕ → ℝ) :
    ((Fintype.card X : ℝ)-S.card) *
      avg (fun π : Equiv.Perm X => f (hits A S π) * mark A (π x)) =
    avg (fun π : Equiv.Perm X => f (hits A S π) * (A.card - (hits A S π : ℝ))) := by
  have t (π : Equiv.Perm X) :
      A.card - (hits A S π : ℝ) = ∑ y ∈ Sᶜ, (mark A (π y) : ℝ) := by
    rw [sub_eq_iff_eq_add,hits,Nat.cast_sum,add_comm,sum_add_sum_compl,charge]
  simp only [t,mul_sum,Avg.sum]
  rw [sum_congr rfl (fun y hy => exchange A hx (mem_compl.mp hy) f),sum_const,
    nsmul_eq_mul,Finset.card_compl,Nat.cast_sub S.card_le_univ]

theorem mark_mean (A : Finset X) (x : X) :
    avg (fun π : Equiv.Perm X => (mark A (π x):ℝ)) = frac A := by
  have : Nonempty X := ⟨x⟩
  have h := outside_mass A (notMem_empty x) (fun _ => 1)
  simp only [card_empty,Nat.cast_zero,sub_zero,one_mul,hits,sum_empty,Avg.const] at h
  unfold frac
  exact (eq_div_iff (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr this).ne')).mpr
    ((mul_comm _ _).trans h)

theorem hits_mean (A S : Finset X) :
    avg (fun π : Equiv.Perm X => (hits A S π:ℝ)) = S.card * frac A := by
  simp only [hits,Nat.cast_sum,Avg.sum,mark_mean,sum_const,nsmul_eq_mul]

omit [Fintype X] in
theorem hits_insert (A : Finset X) (hx : x ∉ S) (π : Equiv.Perm X) :
    hits A (insert x S) π = hits A S π + mark A (π x) := by
  rw [hits,hits,sum_insert hx,add_comm]

end PolylogExtractors.Shortfall

end

/-! ## Variance bound by deleting a single position -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Urn

variable {X : Type} [Fintype X] {A S : Finset X} {x : X}

theorem frac_mul (A : Finset X) (pos : 0 < Fintype.card X) :
    (Fintype.card X:ℝ)*frac A = A.card :=
  mul_div_cancel₀ _ (by exact_mod_cast pos.ne')

theorem frac_nn (A : Finset X) : 0 ≤ frac A := by unfold frac; positivity

theorem frac_le (A : Finset X) (pos : 0 < Fintype.card X) : frac A ≤ 1 :=
  (div_le_one (by exact_mod_cast pos : (0:ℝ) < Fintype.card X)).mpr
    (by exact_mod_cast A.card_le_univ)

theorem exposed (hx : x ∉ S) : S.card < Fintype.card X :=
  Nat.lt_of_succ_le (by simpa only [card_insert_of_notMem hx] using (insert x S).card_le_univ)

theorem neg_corr (A : Finset X) (hx : x ∉ S) :
    avg (fun π : Equiv.Perm X => (hits A S π:ℝ) * mark A (π x)) ≤ S.card * frac A * frac A := by
  have l := exposed hx
  have e := outside_mass A hx (fun i => (i:ℝ))
  have v := Avg.square (X := Equiv.Perm X) (fun π => (hits A S π:ℝ))
  simp only [mul_sub,Avg.sub,Avg.mulc,hits_mean,← pow_two] at e v
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (show (S.card:ℝ) < Fintype.card X by exact_mod_cast l))
  rw [e]
  refine (sub_le_sub_left v _).trans_eq ?_
  linear_combination -S.card * frac A * (frac_mul A ((Nat.zero_le _).trans_lt l))

theorem second (A S : Finset X) :
    avg (fun π : Equiv.Perm X => (hits A S π:ℝ)^2) ≤
      (S.card * frac A)^2 + S.card * frac A := by
  induction S using Finset.induction_on with
  | empty => simp [hits,Avg.czero]
  | @insert x S hx ih =>
    have step (π : Equiv.Perm X) : (hits A (insert x S) π:ℝ)^2 =
        (hits A S π:ℝ)^2 + 2*((hits A S π:ℝ)*mark A (π x)) + mark A (π x) := by
      rw [hits_insert A hx,Nat.cast_add]
      unfold mark
      split <;> push_cast <;> ring
    simp only [step,Avg.add,Avg.cmul,mark_mean,card_insert_of_notMem hx,Nat.cast_add,Nat.cast_one]
    linarith only [ih,neg_corr A hx,sq_nonneg (frac A)]

theorem variance (A S : Finset X) :
    avg (fun π : Equiv.Perm X => ((hits A S π:ℝ) - S.card*frac A)^2) ≤ S.card*frac A := by
  simp only [sub_sq,Avg.add,Avg.sub,mul_assoc,Avg.cmul,Avg.mulc,hits_mean,Avg.const]
  linarith only [second A S]

end PolylogExtractors.Shortfall

end

/-! ## Binomial tests and independence of the last draw -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Sampling

@[expose] def toss (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ range (n+1), f i * bin n p i

@[expose] def tick (p : ℝ) (f : ℕ → ℝ) (i : ℕ) :=
  (1-p)*f i + p*f (i+1)

@[expose] def gap (z : ℝ) (i : ℕ) := pos (z-i)

theorem toss_zero (p : ℝ) (f : ℕ → ℝ) : toss p 0 f = f 0 := by
  simp [toss,bin]

private theorem recurrence (n i : ℕ) (p : ℝ) :
    bin (n+1) p (i+1) = p * bin n p i + (1-p) * bin n p (i+1) := by
  by_cases h : i < n
  · unfold bin
    rw [Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ,
      show n-i = n-(i+1)+1 by omega, pow_succ (1-p),pow_succ p]
    ring
  unfold bin
  rw [Nat.choose_succ_succ,Nat.choose_eq_zero_of_lt (by omega : n < i+1),Nat.add_zero,
    Nat.succ_sub_succ,pow_succ p,Nat.cast_zero]
  ring

theorem toss_succ (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    toss p (n+1) f = toss p n (tick p f) := by
  unfold toss tick
  rw [sum_range_succ']
  simp only [recurrence,mul_add,add_mul,sum_add_distrib]
  rw [sum_range_succ (fun i => f (i+1) * ((1-p) * bin n p (i+1))),
      sum_range_succ' (fun i => (1-p) * f i * bin n p i)]
  have h := sum_congr (s₁ := range n) (s₂ := range n) (f := fun i => f (i+1) *
    ((1-p)*bin n p (i+1)))
    (g := fun i => (1-p)*f (i+1)*bin n p (i+1)) rfl fun i _ => by ring
  rw [h,sum_congr (s₁ := range (n+1)) (s₂ := range (n+1))
    (f := fun i => f (i+1) * (p*bin n p i))
    (g := fun i => p*f (i+1)*bin n p i) rfl (fun i _ => by ring)]
  have b0 : bin (n+1) p 0 = (1-p)*bin n p 0 := by
    simp only [bin,Nat.choose_zero_right,Nat.sub_zero,pow_succ (1-p)]
    ring
  have b1 : bin n p (n+1) = 0 := by simp [bin]
  rw [b0,b1]
  ring

theorem toss_mono {p : ℝ} (a : 0 ≤ p) (b : p ≤ 1) (n : ℕ) {f g : ℕ → ℝ}
    (h : ∀ i, f i ≤ g i) : toss p n f ≤ toss p n g := by
  have := sub_nonneg.mpr b
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (by unfold bin; positivity)

theorem toss_add (p : ℝ) (n : ℕ) (f g : ℕ → ℝ) :
    toss p n (fun i => f i + g i) = toss p n f + toss p n g := by
  simp only [toss,add_mul,sum_add_distrib]

theorem toss_scale (p : ℝ) (n : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    toss p n (fun i => c * f i) = c * toss p n f := by
  simp only [toss,mul_assoc,mul_sum]

theorem toss_step (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    toss p (n+1) f = (1-p)*toss p n f + p*toss p n (fun i => f (i+1)) := by
  rw [toss_succ]
  unfold tick
  rw [toss_add,toss_scale,toss_scale]

end PolylogExtractors.Shortfall

end
