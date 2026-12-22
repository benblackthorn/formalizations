module

public import PEShortfallHalf

public section
noncomputable section

open PolylogExtractors.Mosaic.Joint renaming fiberAt → fibre

/-! # The two integer losses that require a finite-profile comparison -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

variable {p : Context} {m r : ℕ} {ε : ℝ} {mode : Mode}

/-- Sum case with unit deficit, no observation, r = 2 and k₂ below n. -/
@[expose] def exceptional (p : Context) (mode : Mode) (r : ℕ) : Prop :=
  p.lack mode = 1 ∧ p.u = 0 ∧ r = 2 ∧ mode = .sum ∧ p.k₂ < p.n

theorem bonuses (h : p.k₂ ≤ p.n) (a : 1 ≤ p.lack mode) (r₀ : 0 < r)
    (b : p.bonus mode r < r) (regular : ¬ exceptional p mode r) :
    (p.bonus mode r = 0 ∧
      (4 ≤ p.lack mode ∨ (p.lack mode = 3 ∧ (1 ≤ r-1 ∨ 0 < p.u)) ∨
        (p.lack mode = 2 ∧ 0 < p.u ∧ r-1 ≤ 1))) ∨
    (2 ≤ r ∧ 1 ≤ p.bonus mode r ∧ (2 ≤ p.lack mode ∨ 0 < p.u ∨ 1 ≤ r-2)) := by
  by_cases z : p.bonus mode r = 0
  · left
    refine ⟨z,?_⟩
    simp only [Context.bonus] at z
    split_ifs at z
    omega
  right
  refine ⟨by omega,by omega,?_⟩
  by_contra! f
  have eq : p.lack mode = 1 := by omega
  have u : p.u = 0 := by omega
  have rr : r = 2 := by omega
  have m : mode = .pair ∨ p.k₂ = p.n := by
    by_cases y : p.k₂ = p.n
    · exact .inr y
    left
    cases mode
    · rfl
    exact (regular ⟨eq,u,rr,rfl,lt_of_le_of_ne h y⟩).elim
  simp [Context.bonus,eq,u,rr,m] at b

theorem within (a : p.k₁ ≤ p.n) (b : p.k₂ ≤ p.n)
    (fit : p.u+r+24 ≤ p.small) (hes : (2:ℝ)^(r+2)*ε^2 = 1)
    (hm : p.optimalBits mode r < m) (regular : ¬ exceptional p mode r)
    (narrow : m + p.u ≤ p.available mode) (F : Word p.n → Word p.n → Word m) :
    attack p mode ε F := by
  have high : p.u+r ≤ p.available mode := by
    have := (le_min_iff.mp fit).1
    cases mode <;> simp only [Context.available,cond] <;> omega
  have dom : p.available mode ≤ Disclosure.ambient mode p.n := by
    cases mode <;> simp only [Context.available,cond,Disclosure.ambient] <;> omega
  have nonzero : 0 < r := by
    by_contra! zero
    have z : r = 0 := by omega
    rw [Context.optimalBits,ite_eq_left z,Context.length] at hm
    omega
  have miss : 1 ≤ p.lack mode := by
    by_contra! zero
    rw [Context.optimalBits,ite_eq_right nonzero.ne',ite_eq_left (by omega)] at hm
    omega
  rw [Context.optimalBits,ite_eq_right nonzero.ne',ite_eq_right (by omega),Context.length] at hm
  have cost : p.bonus mode r < r := by omega
  rcases bonuses b miss nonzero cost regular with ⟨z,h⟩|⟨lo,gt,h⟩
  · refine strict a b (j := r-1) (by omega) (first_bit h) ?_ ?_ F
    · have l := accuracy_sq (j := r-1) hes 1 (by omega)
      norm_num at l
      nlinarith only [l]
    unfold Context.length
    omega
  refine strict a b (j := r-2) (by omega) (second_bit miss h) ?_ ?_ F
  · have l := accuracy_sq (j := r-2) hes 2 (by omega)
    norm_num at l
    nlinarith only [l]
  unfold Context.length
  omega

end PolylogExtractors.Shortfall

end

/-! ## The unrestricted converse outside the quarter boundary -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

variable {p : Context} {m r : ℕ} {ε : ℝ} {mode : Mode}

theorem over_half (a : p.k₁ ≤ p.n) (b : p.k₂ ≤ p.n) (fit : p.u < p.small)
    (hes : (2:ℝ)^(r+2)*ε^2 = 1) (hm : p.optimalBits mode r < m)
    (big : p.available mode < m+p.u) (F : Word p.n → Word p.n → Word m) :
    attack p mode ε F := by
  have t : (4:ℝ) ≤ 2^(r+2) := by
    exact le_trans (by norm_num : (4:ℝ) ≤ 2^2)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 2 ≤ r+2 by omega))
  have l : ε ≤ 1/2 := by nlinarith only [mul_le_mul_of_nonneg_right t (sq_nonneg ε),hes]
  have d : ε = 1/2 → p.available mode + 1 < m+p.u ∨ m < Disclosure.ambient mode p.n := by
    intro eq
    subst ε
    have zero : r = 0 := by
      by_contra! k
      have g : (8:ℝ) ≤ 2^(r+2) := by
        exact le_trans (by norm_num : (8:ℝ) ≤ 2^3)
          (pow_le_pow_right₀ (by norm_num) (by omega))
      linarith only [hes,g]
    rw [Context.optimalBits,ite_eq_left zero,Context.length] at hm
    have dom : p.available mode ≤ Disclosure.ambient mode p.n := by
      cases mode <;> simp only [Context.available,cond,Disclosure.ambient] <;> omega
    unfold Context.lack at hm
    split at hm <;> omega
  obtain ⟨u,v⟩ := lt_min_iff.mp fit
  have pos : 0 < p.k₂ := by omega
  cases mode
  · exact too_large_pair a b u pos big l d F
  exact too_large_sum a b u pos big l d F

/-- Every larger output fails even for a map given both arguments.
Only the exceptional sum boundary uses the translation constraint. -/
theorem unrestricted (a : p.k₁ ≤ p.n) (b : p.k₂ ≤ p.n) (fit : p.u+r+24 ≤ p.small)
    (hes : (2:ℝ)^(r+2)*ε^2 = 1) (hm : p.optimalBits mode r < m)
    (regular : ¬ exceptional p mode r) (F : Word p.n → Word p.n → Word m) :
    attack p mode ε F := by
  rcases lt_or_ge (p.available mode) (m+p.u) with g|g
  · exact over_half a b (by omega) hes hm g F
  exact within a b fit hes hm regular g F

end PolylogExtractors.Shortfall

end

/-! ## An auxiliary matching adapted to the output fibres -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

variable {X L : Type} [Fintype X] [Fintype L]

omit [Fintype L] in
theorem in_fibre {F : X → L} {w : L} {x : X} : x ∈ fibre F w ↔ F x = w := by
  simp [fibre]

/-- A fibre of size at least two gets a full edge of the matching. -/
theorem matching (F : X → L) (e : Fintype.card X = 2*Fintype.card L) :
    ∃ d : X ≃ L × Bool, ∀ w, 2 ≤ (fibre F w).card →
      ∃ x ∈ fibre F w, ∃ y ∈ fibre F w, x ≠ y ∧ (d x).1 = (d y).1 := by
  let I := {w : L // 2 ≤ (fibre F w).card}
  have take (w : I) : ∃ g : Bool ↪ X, ∀ b, F (g b) = w.val := by
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card Bool ≤ Fintype.card (fibre F w.val) by
        rw [Fintype.card_bool,Fintype.card_coe]; exact w.property)
    exact ⟨g.trans ⟨Subtype.val,Subtype.val_injective⟩,fun b => in_fibre.mp (g b).property⟩
  choose g h using take
  let u (i : I × Bool) := g i.1 i.2
  let v (i : I × Bool) := (i.1.val,i.2)
  have hu : Function.Injective u := by
    rintro ⟨w,a⟩ ⟨t,b⟩ k
    change g w a = g t b at k
    have s : w = t := Subtype.ext ((h w a).symm.trans ((congrArg F k).trans (h t b)))
    subst t
    exact Prod.ext rfl ((g w).injective k)
  have hv : Function.Injective v :=
    fun _ _ k => Prod.ext (Subtype.ext (Prod.mk.inj k).1) (Prod.mk.inj k).2
  let d := Fintype.equivOfCardEq (show Fintype.card X = Fintype.card (L × Bool) by
    rw [e,Fintype.card_prod,Fintype.card_bool,mul_comm])
  obtain ⟨π,l⟩ := Equiv.Perm.exists_extending_pair (d ∘ u) v (d.injective.comp hu) hv
  refine ⟨d.trans π,fun w b => ?_⟩
  let i : I := ⟨w,b⟩
  refine ⟨g i false,in_fibre.mpr (h i false),g i true,in_fibre.mpr (h i true),
    (g i).injective.ne (by decide),?_⟩
  exact (congrArg Prod.fst (l (i,false))).trans (congrArg Prod.fst (l (i,true))).symm

omit [Fintype X] [Fintype L] in
theorem matched_short (d : X ≃ L × Bool) (A : Finset X)
    (h : ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ (d x).1 = (d y).1) :
    (A.image (fun x => (d x).1)).card < A.card := by
  obtain ⟨x,hx,y,hy,ne,eq⟩ := h
  exact lt_of_le_of_ne card_image_le fun k => ne ((card_image_iff.mp k) hx hy eq)

end PolylogExtractors.Shortfall

end

/-! ## Joint inclusion of two positions in a half sample -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

open Urn
variable {L : Type} [Fintype L] {A : Finset L} {x y : L}

/-- Indicator that π sends every element of T into A. -/
@[expose] def covered (A T : Finset L) (π : Equiv.Perm L) : ℝ :=
  if ∀ i ∈ T, π i ∈ A then 1 else 0

/-- Probability that a uniform permutation sends T into A. -/
@[expose] def coverage (A T : Finset L) : ℝ := avg (covered A T)

/-- For even M≥4, probability a random half contains two specified distinct labels. -/
@[expose] def rate (M : ℝ) := (M-2)/(4*(M-1))

theorem coverage_nn (A T : Finset L) : 0 ≤ coverage A T := by
  exact Avg.nonneg fun π => by unfold covered; split <;> norm_num

theorem coverage_empty (A : Finset L) : coverage A ∅ = 1 := by
  unfold coverage
  refine (Avg.cong (f := covered A ∅) (g := fun _ => 1) (fun π => by
    simp [covered])).trans (Avg.const _)

theorem coverage_one (a : 4 ≤ Fintype.card L) (h : 2*A.card = Fintype.card L) (x : L) :
    coverage A {x} = 1/2 := by
  have t (π : Equiv.Perm L) : covered A {x} π = mark A (π x) := by
    simp [covered,mark]
  rw [coverage,Avg.cong t,mark_mean,frac,div_eq_div_iff
    (by exact_mod_cast (show Fintype.card L ≠ 0 by omega)) (by norm_num)]
  rw [one_mul,mul_comm]
  exact_mod_cast h

theorem coverage_two (a : 4 ≤ Fintype.card L) (h : 2*A.card = Fintype.card L) (ne : x ≠ y) :
    coverage A {x,y} = rate (Fintype.card L) := by
  have t (π : Equiv.Perm L) : covered A {x,y} π = (hits A {x} π:ℝ)*mark A (π y) := by
    simp only [hits,sum_singleton]
    by_cases u : π x ∈ A <;> by_cases v : π y ∈ A <;> simp [covered,mark,u,v]
  have w (π : Equiv.Perm L) :
      (hits A {x} π:ℝ)*(A.card-(hits A {x} π:ℝ)) = covered A {x} π * (A.card-1:ℝ) := by
    simp only [hits,sum_singleton]
    by_cases u : π x ∈ A <;> simp [covered,mark,u]
  have e := outside_mass A (show y ∉ ({x} : Finset L) by simpa using ne.symm) (fun i => (i:ℝ))
  rw [card_singleton,Nat.cast_one,Avg.cong w,Avg.mulc] at e
  change _ = coverage A {x} * _ at e
  rw [coverage_one a h] at e
  have k : 2*(A.card:ℝ) = Fintype.card L := by exact_mod_cast h
  have l : (4:ℝ) ≤ Fintype.card L := by exact_mod_cast a
  rw [coverage,Avg.cong t,rate,eq_div_iff (by linarith : (4:ℝ)*(Fintype.card L-1) ≠ 0)]
  linarith only [e,k]

theorem coverage_small (a : 4 ≤ Fintype.card L) (h : 2*A.card = Fintype.card L)
    {T : Finset L} (b : T.card ≤ 1) : 1/2 ≤ coverage A T := by
  rcases b.eq_or_lt with e|e
  · obtain ⟨x,rfl⟩ := card_eq_one.mp e
    exact (coverage_one a h x).ge
  rw [card_eq_zero.mp (by omega : T.card = 0),coverage_empty]
  norm_num

theorem coverage_pair (a : 4 ≤ Fintype.card L) (h : 2*A.card = Fintype.card L)
    {T : Finset L} (b : T.card ≤ 2) : rate (Fintype.card L) ≤ coverage A T := by
  rcases b.eq_or_lt with e|e
  · obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp e
    exact (coverage_two a h ne).ge
  refine le_trans ?_ (coverage_small a h (show T.card ≤ 1 by omega))
  have l : (4:ℝ) ≤ Fintype.card L := by exact_mod_cast a
  rw [rate,div_le_iff₀ (by linarith : (0:ℝ)<4*(Fintype.card L-1))]
  linarith

end PolylogExtractors.Shortfall

end

/-! ## A translated sample with a small extra atom at zero -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

variable {X : Type} [Fintype X] [Zero X]

/-- Choose zero with probability 1/|X| and otherwise draw a uniform shift. -/
@[expose] def tilt (x : X) : ℝ :=
  (1-1/(Fintype.card X:ℝ))/Fintype.card X + if x = 0 then 1/(Fintype.card X:ℝ) else 0

theorem tilt_nn (x : X) : 0 ≤ tilt x := by
  have n : 1 ≤ (Fintype.card X:ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card X from Fintype.card_pos)
  have h : 0 ≤ 1-1/(Fintype.card X:ℝ) :=
    sub_nonneg.mpr ((div_le_one (by linarith)).mpr n)
  unfold tilt
  split <;> positivity

theorem tilt_sum : ∑ x : X, tilt x = 1 := by
  rw [show (∑ x : X, tilt x) = (Fintype.card X:ℝ)*((1-1/(Fintype.card X:ℝ))/Fintype.card X) +
    1/(Fintype.card X:ℝ) by simp [tilt,sum_add_distrib],mul_div_cancel₀ _ (by positivity)]
  ring

theorem tilt_source {k : ℕ} (h : 2*2^k ≤ Fintype.card X) : Source (@tilt X _ _) k := by
  refine ⟨tilt_nn,tilt_sum,fun x => ?_⟩
  have s : 1-1/(Fintype.card X:ℝ) ≤ 1 := sub_le_self _ (by positivity)
  have d : 2*(2:ℝ)^k ≤ Fintype.card X := by exact_mod_cast h
  refine le_trans ?_ (show (2:ℝ)/(Fintype.card X:ℝ) ≤ 1/2^k from
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by rwa [one_mul]))
  have b := div_le_div_of_nonneg_right s (Nat.cast_nonneg (α := ℝ) (Fintype.card X))
  unfold tilt
  split
  · refine (add_le_add_left b _).trans_eq ?_
    ring
  rw [add_zero]
  exact b.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

theorem tilt_zero : 0 < tilt (0:X) := by
  have n : 1 ≤ (Fintype.card X:ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card X from Fintype.card_pos)
  have h := sub_nonneg.mpr ((div_le_one (show (0:ℝ) < Fintype.card X by linarith)).mpr n)
  rw [tilt,ite_eq_left rfl]
  positivity

theorem tilt_pair {M : ℕ} (e : Fintype.card X = 2*M) (a : 4 ≤ M) {x : X} (ne : x ≠ 0) :
    1/(M:ℝ) < tilt (0:X) + tilt x := by
  rw [tilt,tilt,ite_eq_left rfl,ite_eq_right ne,e,Nat.cast_mul,Nat.cast_ofNat]
  have m : (4:ℝ) ≤ M := by exact_mod_cast a
  have n : (0:ℝ) < M := by linarith
  field_simp
  linarith

end PolylogExtractors.Shortfall

end

/-! ## Strict gain from a matched pair and from a small fibre -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

variable {X : Type} [Fintype X] [Zero X] {M : ℕ} {g : X → ℝ}

theorem tilt_ge {a : ℝ} (h : ∀ x, a ≤ g x) :
    a ≤ ∑ x, tilt x * g x := by
  refine le_trans ?_ (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (tilt_nn x))
  rw [← sum_mul,tilt_sum,one_mul]

theorem tilt_strict (h : ∀ x, 0 ≤ g x) (e : 0 < g 0) :
    0 < ∑ x, tilt x * g x := by
  exact sum_pos' (fun x _ => mul_nonneg (tilt_nn x) (h x)) ⟨0,mem_univ _,mul_pos tilt_zero e⟩

omit [Fintype X] [Zero X] in
theorem rates (a : 4 ≤ M) :
    0 < rate M ∧ rate M < 1/2 ∧ rate M + 1/(M:ℝ)*(1/2-rate M) = 1/4 := by
  have m : (4:ℝ) ≤ M := by exact_mod_cast a
  have d : 0 < (M:ℝ)-1 := by linarith
  have t : 0 < (M:ℝ)-2 := by linarith
  have n : (0:ℝ) < M := by linarith
  unfold rate
  refine ⟨by positivity,?_,?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    linarith
  field_simp
  ring

theorem tilt_gain (e : Fintype.card X = 2*M) (a : 4 ≤ M) {x : X} (ne : x ≠ 0)
    (h : ∀ y, rate M ≤ g y) (first : 1/2 ≤ g 0) (other : 1/2 ≤ g x) :
    1/4 < ∑ y, tilt y * g y := by
  let b := rate M
  let d := 1/2-b
  have t : 0 < d := sub_pos.mpr (rates a).2.1
  have l (y : X) : b + (if y = 0 then d else 0) + (if y = x then d else 0) ≤ g y := by
    by_cases hy : y = 0
    · subst y
      rw [ite_eq_left rfl,ite_eq_right ne.symm,add_zero,show b+d = 1/2 by unfold d; ring]
      exact first
    rw [ite_eq_right hy,add_zero]
    by_cases he : y = x
    · subst y
      rw [ite_eq_left rfl,show b+d = 1/2 by unfold d; ring]
      exact other
    rw [ite_eq_right he,add_zero]
    exact h y
  refine lt_of_lt_of_le ?_ (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (l y) (tilt_nn y))
  simp only [mul_add,mul_ite,mul_zero,sum_add_distrib,← sum_mul,tilt_sum,one_mul,
    sum_ite_eq',mem_univ,ite_true]
  rw [add_assoc,← add_mul,← (rates a).2.2]
  exact add_lt_add_right (mul_lt_mul_of_pos_right (tilt_pair e a ne) t) _

end PolylogExtractors.Shortfall

end
