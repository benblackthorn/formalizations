module

public import PEShortfallShiftUpper

public section
noncomputable section

/-! # A uniform shift pays at most a quarter -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

variable {k n : ℕ} {p q : Word (k+1) → ℝ}

theorem at_full {f : Word n → ℝ} (h : Source f n) (x : Word n) : f x = 1/(2:ℝ)^n := by
  refine (sum_eq_sum_iff_of_le (s := univ) (fun i _ => h.2.2 i)).mp ?_ x (mem_univ _)
  rw [h.2.1,sum_const,card_univ,nsmul_eq_mul,TV.card_real]
  field_simp

theorem one_quarter (h : 2 ≤ k) (hp : Source p k) (hq : Source q (k+1))
    (T : Word (k+1) → Word k → ℝ) (u : ∀ y z, 0 ≤ T y z ∧ T y z ≤ 1) :
    ∑ x, ∑ y, p x * q y * 1 * (T y (bucket k (x+y)) - avg (T y)) ≤ 1/4 := by
  rw [sum_comm]
  calc
    _ = 1 / (2:ℝ)^(k+1) * ∑ y, ∑ x, p x * (T y (bucket k (x+y)) - avg (T y)) := by
      simp only [mul_sum,at_full hq,mul_one]
      exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring
    _ ≤ 1 / (2:ℝ)^(k+1) * ∑ y, (2:ℝ)^k * ∑ s, p (west s+y) * p (east s+y) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => shift_upper h hp _ (T y) (u y))
        (by positivity)
    _ ≤ 1 / (2:ℝ)^(k+1) * ((2:ℝ)^k * (1/2)) := by
      rw [← mul_sum]
      gcongr
      exact opposite_sum h hp
    _ = _ := by rw [pow_succ]; field_simp; ring

end PolylogExtractors.Shortfall

end

/-! ## The two output layouts for error one quarter -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

variable {k : ℕ} {p q : Word (k+1) → ℝ}

theorem sum_bound (h : 2 ≤ k) (hp : Source p k) (hq : Source q (k+1))
    (A : Word (k+1) → Word (k+1) → Word 0) :
    distance p q (fun _ _ => 1) (fun x y => (y,A x y))
      (fun x y => bucket k (x+y)) ≤ 1/4 := by
  have a : A = fun _ _ => 0 := funext fun _ => funext fun _ => funext fun i => Fin.elim0 i
  rw [a]
  obtain ⟨T,t,e⟩ := TV.optimal p q (fun _ _ => 1) (fun _ y => (y,(0 : Word 0)))
    (fun x y => bucket k (x+y))
  exact e.ge.trans (one_quarter h hp hq (fun y => T (y,0)) (fun y => t (y,0)))

theorem pair_bound (h : 2 ≤ k) (hp : Source p k) (hq : Source q (k+1))
    (A : Word (k+1) → Word (k+1) → Word 0) :
    distance p q (fun _ _ => 1) A
      (fun x y => Fin.append (bucket k (x+y)) y) ≤ 1/4 := by
  have a : A = fun _ _ => 0 := funext fun _ => funext fun _ => funext fun i => Fin.elim0 i
  rw [a]
  obtain ⟨T,t,e⟩ := TV.optimal p q (fun _ _ => 1) (fun _ _ => (0 : Word 0))
    (fun x y => Fin.append (bucket k (x+y)) y)
  let S (y : Word (k+1)) (z : Word k) := T 0 (Fin.append z y)
  have s : ∑ y, q y * avg (S y) = avg (T 0) := by
    rw [← Grid.append_avg (n := k) (m := k+1) (T 0), Avg.interchange]
    change _ = avg (fun y => avg (S y))
    rw [avg,TV.card_real]
    simp only [at_full hq,← mul_sum]
    ring
  refine e.ge.trans (le_trans ?_ (one_quarter h hp hq S (fun _ _ => t _ _)))
  unfold TV.score
  apply le_of_eq
  simp only [mul_one,mul_sub,sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun x _ => by
    rw [← sum_mul,← mul_sum,hq.2.1,mul_one,← s,mul_sum]
    simp only [mul_assoc]

end PolylogExtractors.Shortfall

end

/-! ## Selecting the uniform source from the given entropies -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

/-- At deficit one the sum case requires a uniform second input. -/
abbrev QuarterCases (mode : Mode) :=
  {p : Context // 3 ≤ p.n ∧ p.k₁ ≤ p.n ∧ p.k₂ ≤ p.n ∧ p.u = 0 ∧
    p.lack mode = 1 ∧ (mode = .sum → p.k₂ = p.n)}

variable {mode : Mode}

theorem right_width (i : QuarterCases mode) :
    width mode i.val.n = i.val.available mode := by
  obtain ⟨⟨n,a,b,u,ρ⟩,h,f,g,r,e,_⟩ := i
  change u = 0 at r
  cases mode <;> simp only [Context.lack,Context.available,cond,Disclosure.ambient,
    width] at e ⊢ <;> omega

theorem write_secure (i : QuarterCases mode) :
    Highest.secure i.val mode (1/4) (write mode i.val.k₁) := by
  obtain ⟨⟨n,a,b,u,ρ⟩,h,f,g,r,e,s⟩ := i
  change u = 0 at r
  change 3 ≤ n at h
  change a ≤ n at f
  change b ≤ n at g
  unfold Context.lack at e
  subst u
  obtain _ | k := n
  · omega
  have t : 2 ≤ k := by omega
  intro μ ν A p q _
  cases mode
  · change distance μ ν (fun _ _ => 1) A
      (fun x y => Fin.append (bucket k (x+y)) (if a = k+1 then x else y)) ≤ 1/4
    simp only [Context.available,cond,Disclosure.ambient] at e
    by_cases d : a = k+1
    · have w : b = k := by omega
      subst b a
      simp only [ite_true]
      rw [TV.flip]
      rw [show (fun y x : Word (k+1) => Fin.append (bucket k (x+y)) x) =
          (fun y x => Fin.append (bucket k (y+x)) x) from
            funext fun y => funext fun x => by rw [add_comm x]]
      exact pair_bound t q p _
    have y : b = k+1 := by omega
    have x : a = k := by omega
    simp only [ite_eq_right d]
    subst a b
    exact pair_bound t p q _
  simp only [Context.available,cond,Disclosure.ambient] at e
  have y : b = k+1 := s rfl
  have x : a = k := by omega
  subst a b
  exact ⟨sum_bound t p q A,fun v => False.elim ((Nat.ne_of_lt (Nat.lt_succ_self k)) v)⟩

end PolylogExtractors.Shortfall

end

/-! ## An executable construction at the exact quarter boundary -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

theorem quarter (mode : Mode) :
    Construct (fun i : QuarterCases mode => i.val.n) (fun i => i.val.available mode)
      (fun i => i.val.args) (fun i F => Highest.secure i.val mode (1/4) F) := by
  let N (i : QuarterCases mode) := i.val.n
  let L (w : Calls N) := N w.1
  let v (w : Calls N) := registers (w.1.val.args ++ [number w.2.1,number w.2.2])
  refine ⟨fun i z => Strip.relabel (right_width i) (write mode i.val.k₁ z),?_,?_⟩
  · intro i
    exact (show ∀ {m : ℕ} (e : width mode i.val.n = m),
      Highest.secure i.val mode (1/4)
        (fun z => Strip.relabel e (write mode i.val.k₁ z)) from
          fun e => by cases e; exact write_secure i) (right_width i)
  have b := Bounded.self L
  have c : Small L v L := ⟨Program.load (v := v) (.const 0) (show Fits L L from b.fits),b⟩
  have u : Bounded L (fun w => w.1.val.k₁) := b.of_le fun w => w.1.property.2.1
  have t : Program L v (fun w => w.1.val.k₁) :=
    Program.load (v := v) (.const 1) (show Fits L (fun w => w.1.val.k₁) from u.fits)
  have p : Program L v (fun w => number w.2.1) :=
    .load (v := v) (.const 5) (b.word fun w => w.2.1)
  have q : Program L v (fun w => number w.2.2) :=
    .load (v := v) (.const 6) (b.word fun w => w.2.2)
  exact (write_program mode c t p q).relabel (fun w => right_width w.1)

end PolylogExtractors.Shortfall

end

/-! ## Zero deficit and the exceptional gain at error one quarter -/

section

open Classical Finset

namespace PolylogExtractors.Maximum
open Highest
variable {A C : ℕ} {m : Mode} {T P Q : Goal → Prop} {L : Goal → ℕ}

theorem optimum_zero (hc : 2 ≤ C) (a : ∀ p, T p → p.standard A C m)
    (h : ∀ p, T p → p.r ≠ 0 ∧ p.lack m = 0) :
    Attain T m (fun p => p.optimalBits m p.r) := by
  refine (plain hc a 0 ?_).resize ?_
  · intro p t ε x _
    have hu := ambient_le (a p t)
    have hv := (h p t).2
    unfold Context.lack at hv
    exact Or.inr ⟨by omega,by omega,x⟩
  intro p t
  simp [Context.optimalBits,(h p t).1,(h p t).2]

/-- Quarter-error two-bit bonus at deficit one without observations, requiring full second
entropy for sums. -/
@[expose] def second (m : Mode) (p : Goal) :=
  p.lack m = 1 ∧ p.u = 0 ∧ p.r = 2 ∧ (m = .pair ∨ p.k₂ = p.n)

theorem quarter_length {p : Goal} (s : p.standard A C m) (hc : 2 ≤ C)
    (h : second m p) : p.available m = p.optimalBits m p.r := by
  obtain ⟨hq,hu,hr,hl⟩ := h
  have hb := (minimum (m:=m) (room hc s).1).2.2
  simp [Context.optimalBits,hq,hr,hu,Context.bonus,hl,Context.length]
  omega

theorem admits {p : Goal} (s : p.standard A C m) (hc : 2 ≤ C) (h : second m p) :
    3 ≤ p.n ∧ p.k₁ ≤ p.n ∧ p.k₂ ≤ p.n ∧ p.u = 0 ∧
    p.lack m = 1 ∧ (m = .sum → p.k₂ = p.n) := by
  have hu := (minimum (m:=m) (room hc s).1).1.trans s.2.1
  exact ⟨by omega,s.2.1,s.2.2.1,h.2.1,h.1,fun e =>
    h.2.2.2.resolve_left (by rw [e];decide)⟩

end PolylogExtractors.Maximum

end

/-! ## Numerical evaluation of the two-bit bonus -/

section

open Classical Finset

namespace PolylogExtractors.Maximum
open Highest
variable {A C : ℕ} {m : Mode} {T P Q : Goal → Prop} {L : Goal → ℕ}

variable {X : Type} {N : X → ℕ} {v : X → ℕ → ℕ}
  {g₀ g₁ g₂ g₃ g₄ g₅ g₆ : X → ℕ}

theorem seven (p₀ : Program N v g₀) (p₁ : Program N v g₁) (p₂ : Program N v g₂)
    (p₃ : Program N v g₃) (p₄ : Program N v g₄) (p₅ : Program N v g₅)
    (p₆ : Program N v g₆) (i : ℕ) :
    Program N v (fun x => registers [g₀ x,g₁ x,g₂ x,g₃ x,g₄ x,g₅ x,g₆ x] i) := by
  match i with
  | 0 => exact p₀
  | 1 => exact p₁
  | 2 => exact p₂
  | 3 => exact p₃
  | 4 => exact p₄
  | 5 => exact p₅
  | 6 => exact p₆
  | _+7 => exact .const 0

theorem optimum_quarter (hc : 2 ≤ C) (a : ∀ p, T p → p.standard A C m)
    (h : ∀ p, T p → second m p) :
    Attain T m (fun p => p.optimalBits m p.r) := by
  refine Attain.resize (L := fun p => p.available m) ?_
    (fun p t => quarter_length (a p t) hc (h p t))
  obtain ⟨F,hg,hf⟩ := Shortfall.quarter m
  let j : Subtype T → Shortfall.QuarterCases m := fun i =>
    ⟨i.val.toContext,admits (a _ i.property) hc (h _ i.property)⟩
  refine ⟨fun i => F (j i),?_,?_⟩
  · intro i
    refine ⟨(room hc (a _ i.property)).1,?_⟩
    intro ε hε e
    rw [(h _ i.property).2.2.1] at e
    norm_num at e
    exact (hg (j i)).mono (by nlinarith)
  have g := inputs hc a
  let π : Inputs T → Calls (fun i : Shortfall.QuarterCases m => i.val.n) :=
    fun z => ⟨j z.1,z.2⟩
  refine hf.runComputed π (Bounded.self _) 7 ?_ ?_
  · exact seven g.n g.x g.y g.u g.rho word₁ word₂
  intro _ i t
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le t
  rw [Nat.add_comm]
  rfl

end PolylogExtractors.Maximum

end

/-! ## Numerical tests for the two exceptional lengths -/

section

open Classical Finset

namespace PolylogExtractors.Maximum
open Highest
variable {A C : ℕ} {m : Mode} {T P Q : Goal → Prop} {L : Goal → ℕ}

namespace Decides
variable {f g : Goal → ℕ}
theorem fixed (b : Prop) : Decides T (fun _ => b) := Program.const _
theorem eq (a : FitsOn T f) (b : FitsOn T g) : Decides T (fun p => f p = g p) := by
  exact (Program.chooseEQ a b (.const 1) (.const 0)).agree fun _ => by simp
theorem le (a : FitsOn T f) (b : FitsOn T g) : Decides T (fun p => f p ≤ g p) := by
  exact (Program.chooseLE a b (.const 1) (.const 0)).agree fun _ => by simp
theorem both (a : Decides T P) (b : Decides T Q) : Decides T (fun p => P p ∧ Q p) := by
  exact (Program.mul a b).agree fun z => by by_cases h : P z.1.val <;> simp [h]
theorem either (a : Decides T P) (b : Decides T Q) : Decides T (fun p => P p ∨ Q p) := by
  exact (Program.chooseLE (.const 1) a (.const 1) b).agree fun z => by
    by_cases h : P z.1.val <;> simp [h]
end Decides

/-- Small-deficit test for the first bonus bit that can pass even at `p.r = 0`. -/
@[expose] def first (m : Mode) (p : Goal) :=
  p.lack m = 1 ∨ p.lack m = 2 ∧ (p.u = 0 ∨ 3 ≤ p.r) ∨
  p.lack m = 3 ∧ p.u = 0 ∧ p.r = 1

theorem Registers.first_test (h : Registers T) (m : Mode) : Decides T (first m) := by
  have q := h.lack m
  exact (Decides.eq q (.const 1)).either
    (((Decides.eq q (.const 2)).both ((Decides.eq h.u (.const 0)).either
      (Decides.le (.const 3) h.r))).either
    ((Decides.eq q (.const 3)).both
      ((Decides.eq h.u (.const 0)).both (Decides.eq h.r (.const 1)))))

theorem Registers.second_test (h : Registers T) (m : Mode) : Decides T (second m) :=
  (Decides.eq (h.lack m) (.const 1)).both ((Decides.eq h.u (.const 0)).both
    ((Decides.eq h.r (.const 2)).both ((Decides.fixed (m = .pair)).either (Decides.eq h.y h.n))))

end PolylogExtractors.Maximum

end

/-! ## Reading the maximum bit length off the table -/

section

open Classical Finset

namespace PolylogExtractors.Maximum
open Highest
variable {A C : ℕ} {m : Mode} {T P Q : Goal → Prop} {L : Goal → ℕ}

variable {p : Goal}

theorem bonus_first (a : first m p) (b : ¬ second m p) :
    p.bonus m p.r = 1 := by
  unfold first at a
  unfold second at b
  simp only [Context.bonus]
  split_ifs <;> tauto

theorem bonus_none (a : ¬ first m p) : p.bonus m p.r = 0 := by
  unfold first at a
  simp only [Context.bonus]
  split_ifs <;> tauto

theorem save_one (h : p.r ≠ 0) (a : first m p) :
    Eligible p m (Prev p 1) := by
  refine Or.inr ⟨by unfold Prev;omega,?_⟩
  unfold first at a
  unfold Prev
  omega

theorem save_length (d : p.u+p.r+24 ≤ p.small)
    (h : p.r ≠ 0) (q : p.lack m ≠ 0) (a : first m p) (b : ¬ second m p) :
    p.length m (Prev p 1) = p.optimalBits m p.r := by
  have hu := (minimum (m:=m) d).2.2
  simp only [Context.optimalBits,h,q,↓reduceIte,bonus_first a b,Context.length,Prev]
  omega

theorem optimum_gain (hc : 1 ≤ C) (g : Quality A C m)
    (a : ∀ p, T p → p.standard A (C*rate precision) m)
    (h : ∀ p, T p → p.r ≠ 0 ∧ p.lack m ≠ 0 ∧ ¬ second m p) :
    Attain T m (fun p => p.optimalBits m p.r) := by
  apply Attain.toggle ((inputs (factor hc) a).first_test m)
  · refine (from_curve hc g 1 (T:=fun p => T p ∧ first m p) (fun p t => a p t.1)
      (fun p t => save_one (h p t.1).1 t.2)).resize ?_
    intro p t
    obtain ⟨hr,hq,hs⟩ := h p t.1
    exact save_length (room (factor hc) (a p t.1)).1 hr hq t.2 hs
  refine (from_curve hc g 0 (T:=fun p => T p ∧ ¬ first m p) (fun p t => a p t.1)
    (fun _ _ => Or.inl rfl)).resize ?_
  intro p t
  obtain ⟨hr,hq,_⟩ := h p t.1
  simp [Context.optimalBits,hr,hq,bonus_none t.2,Prev]

end PolylogExtractors.Maximum

end

/-! ## The ordinary output length at either entropy threshold -/

section

open Classical Finset

namespace PolylogExtractors.Maximum
open Highest
variable {A C : ℕ} {m : Mode} {T P Q : Goal → Prop} {L : Goal → ℕ}

theorem ordinary_of (f : JointCells.Curve A) : Ordinary A := by
  obtain ⟨C,hc,g⟩ := f
  refine ⟨C*rate precision,le_trans (by decide) (factor hc),?_⟩
  intro m
  exact from_curve hc (g m) 0 (T := fun p => p.standard A (C*rate precision) m)
    (fun _ hp => hp) (fun _ _ => Or.inl rfl)

end PolylogExtractors.Maximum

end
