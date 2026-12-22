module

public import PESharpRaw

public section
noncomputable section

/-! # Evaluation and length of the uncompressed branch -/

section

open Classical Finset

namespace PolylogExtractors.Maximum
open Highest
variable {A C : ℕ} {m : Mode} {T P Q : Goal → Prop} {L : Goal → ℕ}

open Endpoints

theorem plain (hc : 2 ≤ C) (a : ∀ p, T p → p.standard A C m) (d : ℕ)
    (j : ∀ p, T p → ∀ ε : ℝ, 0 ≤ ε → (2:ℝ)^(p.r+2)*ε^2 = 1 →
      Case (p.available m) p.u (Disclosure.ambient m p.n+d) ε) :
    Attain T m (fun p => Disclosure.ambient m p.n+d) := by
  refine ⟨fun _ => pad m d,?_,?_⟩
  · intro i
    exact ⟨(room hc (a _ i.property)).1,fun ε x e => uncompressed (j _ i.property ε x e)⟩
  have N : Small (fun z : Inputs T => width z) tape width :=
    ⟨(inputs hc a).n,Bounded.self _⟩
  have z : Program (fun z : Inputs T => width z) tape (fun _ => number (0 : Word d)) :=
    (Program.const 0).agree fun _ => by simp [number]
  cases m
  · exact (word₁.concat word₂ N).concat z (N.add N)
  exact word₁.concat z N

theorem ambient_le {p : Goal} (h : p.standard A C m) :
    p.available m ≤ Disclosure.ambient m p.n := by
  cases m
  · exact Nat.add_le_add h.2.1 h.2.2.1
  exact h.2.1

theorem optimum_half (hc : 2 ≤ C) (a : ∀ p, T p → p.standard A C m) (d : ℕ)
    (h : ∀ p, T p → p.r = 0 ∧ p.lack m + d = 1) :
    Attain T m (fun p => p.optimalBits m p.r) := by
  refine (plain hc a d ?_).resize ?_
  · intro p t ε hε e
    obtain ⟨hr,hq⟩ := h p t
    have hu := ambient_le (a p t)
    unfold Context.lack at hq
    refine Or.inl ⟨by omega,?_⟩
    rw [hr] at e
    norm_num at e
    nlinarith
  intro p t
  obtain ⟨hr,hq⟩ := h p t
  have hu := ambient_le (a p t)
  have hn := (minimum (m:=m) (room hc (a p t)).1).2.2
  simp only [Context.optimalBits,hr,↓reduceIte,show p.lack m ≤ 1 by omega,Context.length]
  unfold Context.lack at hq
  omega

end PolylogExtractors.Maximum

end

/-! ## Reading any of nine input registers -/

section

open Classical Finset

namespace PolylogExtractors.Maximum
open Highest
variable {A C : ℕ} {m : Mode} {T P Q : Goal → Prop} {L : Goal → ℕ}

variable {X : Type} {N : X → ℕ} {v : X → ℕ → ℕ}
  {g₀ g₁ g₂ g₃ g₄ g₅ g₆ g₇ g₈ : X → ℕ}

theorem nine (p₀ : Program N v g₀) (p₁ : Program N v g₁) (p₂ : Program N v g₂)
    (p₃ : Program N v g₃) (p₄ : Program N v g₄) (p₅ : Program N v g₅)
    (p₆ : Program N v g₆) (p₇ : Program N v g₇) (p₈ : Program N v g₈) (i : ℕ) :
    Program N v (fun x => registers [g₀ x,g₁ x,g₂ x,g₃ x,g₄ x,g₅ x,g₆ x,g₇ x,g₈ x] i) := by
  match i with
  | 0 => exact p₀
  | 1 => exact p₁
  | 2 => exact p₂
  | 3 => exact p₃
  | 4 => exact p₄
  | 5 => exact p₅
  | 6 => exact p₆
  | 7 => exact p₇
  | 8 => exact p₈
  | _+9 => exact .const 0

end PolylogExtractors.Maximum

end

/-! ## Using the error curve at a computed output loss -/

section

open Classical Finset

namespace PolylogExtractors.Maximum
open Highest
variable {A C : ℕ} {m : Mode} {T P Q : Goal → Prop} {L : Goal → ℕ}

open JointCells

/-- Remaining loss after recovering d bits, truncated at zero. -/
abbrev Prev (p : Goal) (d : ℕ) := p.r - d

/-- Construct a map certifying `u + r ≤ small` and attaining the profile bound plus a correction
determined by the available moments. -/
abbrev Quality (A C : ℕ) (m : Mode) :=
  Construct (fun i : JointCells.Allowed A C m => i.val.n)
    (fun i => i.val.length m i.val.r)
    (fun i => i.val.args ++ [i.val.r,i.val.H])
    (fun i F => i.val.u + i.val.r ≤ i.val.small ∧
      ∀ b : Bool, (b = true → min (volume i.val m) (128*2^i.val.r) ≤ i.val.H) →
      secure i.val.toContext m (Profile i.val m + fee b i.val.H (load i.val)) F)

theorem from_curve (hc : 1 ≤ C) (f : Quality A C m) (d : ℕ)
    (a : ∀ p, T p → p.standard A (C*rate precision) m)
    (e : ∀ p, T p → Eligible p m (Prev p d)) :
    Attain T m (fun p => p.length m (Prev p d)) := by
  obtain ⟨F,hg,hf⟩ := f
  let j : Subtype T → JointCells.Allowed A C m := fun i =>
    ⟨i.val.cell (Prev i.val d),screen (a _ i.property) (Nat.sub_le _ _)⟩
  refine ⟨fun i => F (j i),?_,?_⟩
  · intro i
    refine ⟨(room (factor hc) (a _ i.property)).1,?_⟩
    intro ε hε he
    exact ((hg (j i)).2 false (by simp)).mono (rounding (e _ i.property) hε he)
  have g := inputs (factor hc) a
  let π : Inputs T → Calls (fun i : JointCells.Allowed A C m => i.val.n) :=
    fun z => ⟨j z.1,z.2⟩
  refine hf.runComputed π (PolylogExtractors.Bounded.self _) 9 ?_ ?_
  · exact nine g.n g.x g.y g.u g.rho (g.r.sub (.const d)) (.const precision) word₁ word₂
  intro _ i h
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm]
  rfl

end PolylogExtractors.Maximum

end

/-! ## One pairing for every dimension at least three -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

variable {k n : ℕ}

/-- Companion to the binary polynomial t^k+t^(k-1)+1. -/
@[expose] def cycle (x : Word k) : Word k := fun i =>
  if i.val+1 < k then digit x (i.val+1) else digit x 0 + digit x (k-1)

theorem cycle_last (h : 2 ≤ k) (x : Word k) :
    cycle x ⟨k-1,by omega⟩ = digit x 0 + digit x (k-1) :=
  ite_eq_right (by dsimp; omega)

theorem cycle_inj (h : 2 ≤ k) : Function.Injective (cycle (k := k)) := by
  intro x y e
  have t (j : ℕ) (a : j < k) (b : 0 < j) : digit x j = digit y j := by
    have f := congrFun e ⟨j-1,by omega⟩
    simp only [cycle, Nat.sub_add_cancel b,ite_eq_left a] at f
    exact f
  have f := congrFun e ⟨k-1,by omega⟩
  rw [cycle_last h,cycle_last h,t (k-1) (by omega) (by omega)] at f
  have g := add_right_cancel f
  funext i
  rw [← Window.get x i,← Window.get y i]
  by_cases hi : i.val = 0
  · rwa [hi]
  exact t _ i.isLt (Nat.pos_of_ne_zero hi)

theorem delta_inj (h : 2 ≤ k) : Function.Injective (fun x : Word k => cycle x + x) := by
  intro x y e
  have f := congrFun e ⟨k-1,by omega⟩
  have v (u : Word k) : u ⟨k-1,by omega⟩ = digit u (k-1) :=
    (Window.get u ⟨k-1,by omega⟩).symm
  simp only [Pi.add_apply,cycle_last h] at f
  rw [v x,v y,
    add_assoc,add_assoc,ZModModule.add_self,ZModModule.add_self,add_zero,add_zero] at f
  have t (j : ℕ) (a : j < k) : digit x j = digit y j := by
    induction j with
    | zero => exact f
    | succ i ih =>
      have r := congrFun e ⟨i,by omega⟩
      simp only [Pi.add_apply,cycle,ite_eq_left a] at r
      have b := ih (by omega)
      rw [← Window.get x ⟨i,by omega⟩,← Window.get y ⟨i,by omega⟩,b] at r
      exact add_right_cancel r
  funext i
  rw [← Window.get x i,← Window.get y i]
  exact t _ i.isLt

/-- Use the low bit to choose the next k bits or their `cycle` transform. -/
@[expose] def bucket (k : ℕ) (x : Word n) : Word k :=
  if digit x 0 = 0 then window k 1 x else cycle (window k 1 x)

end PolylogExtractors.Shortfall

end

/-! ## Computing the pair index by a loop on the bits -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

variable {X : Type} {n m k : X → ℕ} {v : X → ℕ → ℕ}

theorem cycle_program {x : (i : X) → Word (k i)}
    (b : Small n v k) (p : Program n v (fun i => number (x i))) :
    Program n v (fun i => number (cycle (x i))) := by
  apply Program.bits b
  have d := b.index.add (.const 1)
  have w := b.ix k
  have u := (p.ix k).atBit d
  have t := Program.bitPlus ((p.ix k).atBit (.const 0))
    ((p.ix k).atBit (w.sub (.const 1)))
  refine (d.p.chooseLT w.p u t).agree fun z => ?_
  unfold cycle
  split <;> rfl

theorem bucket_program {x : (i : X) → Word (m i)}
    (b : Small n v k) (p : Program n v (fun i => number (x i))) :
    Program n v (fun i => number (bucket (k i) (x i))) := by
  have t := p.extract b (.const 1)
  refine ((p.atBit (.const 0)).chooseEQ (.const 0) t (cycle_program b t)).agree fun i => ?_
  simp only [ZMod.val_eq_zero,bucket]
  split <;> rfl

/-- Output width one bit below the ambient pair or sum length for positive n. -/
@[expose] def width (mode : Mode) (n : ℕ) :=
  match mode with | .pair => n-1+n | .sum => n-1

/-- For pairs, take the bucket of `x + y` followed by `x` if `r = n` and `y` otherwise. For sums,
take the bucket of the sum in `w.1`. -/
@[expose] def write (mode : Mode) {n : ℕ} (r : ℕ) (w : Word n × Word n) :
    Word (width mode n) :=
  match mode with
  | .pair => Fin.append (bucket (n-1) (w.1+w.2)) (if r = n then w.1 else w.2)
  | .sum => bucket (n-1) w.1

theorem write_program (mode : Mode) {x y : (i : X) → Word (n i)}
    (b : Small n v n) (a : Program n v m) (p : Program n v (fun i => number (x i)))
    (q : Program n v (fun i => number (y i))) :
    Program n v (fun i => number (write mode (m i) (x i,y i))) := by
  have d := b.sub (.const 1)
  cases mode
  · have u : Program n v (fun i => number (if m i = n i then x i else y i)) :=
      (a.chooseEQ b.p p q).agree fun i => by split <;> rfl
    exact (bucket_program d (Program.binarySum b p q)).concat u d
  exact bucket_program d p

end PolylogExtractors.Shortfall

end

/-! ## Paired vertices and their distinct differences -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

variable {k : ℕ}

/-- Zero-prefixed representative of the bucket indexed by `cycle x`. -/
@[expose] def west (x : Word k) : Word (k+1) := Fin.cons 0 (cycle x)
/-- One-prefixed representative sharing a bucket with `west x`. -/
@[expose] def east (x : Word k) : Word (k+1) := Fin.cons 1 x

theorem tail_cons (b : ZMod 2) (x : Word k) :
    window k 1 (Fin.cons b x : Word (k+1)) = x := by
  funext i
  rw [window,add_comm 1,show i.val+1 = i.succ.val by rfl,Window.get _ i.succ,Fin.cons_succ]

theorem west_out (x : Word k) : bucket k (west x) = cycle x := by
  rw [bucket,ite_eq_left (show digit (west x) 0 = 0 by rfl)]
  exact tail_cons _ _

theorem east_out (x : Word k) : bucket k (east x) = cycle x := by
  rw [bucket,ite_eq_right (show digit (east x) 0 ≠ 0 by exact one_ne_zero)]
  exact congrArg cycle (tail_cons _ _)

theorem pair_sum (h : 2 ≤ k) (f : Word (k+1) → ℝ) :
    ∑ x, f x = ∑ s, (f (west s) + f (east s)) := by
  let l := Equiv.ofBijective cycle (Finite.injective_iff_bijective.mp (cycle_inj h))
  rw [← (Fin.consEquiv (fun _ : Fin (k+1) => ZMod 2)).sum_comp f,
    Fintype.sum_prod_type,sum_add_distrib]
  change (∑ b : Fin 2, ∑ x : Word k, f (Fin.cons b x)) = _
  rw [Fin.sum_univ_two]
  exact congrArg (· + ∑ x, f (east x)) (l.sum_comp (fun x => f (Fin.cons 0 x))).symm

theorem shifted_inj (h : 2 ≤ k) :
    Function.Injective (fun v : Word (k+1) × Word k =>
      (west v.2 + v.1,east v.2 + v.1)) := by
  rintro ⟨a,x⟩ ⟨b,y⟩ e
  have d := congrArg (fun w : Word (k+1) × Word (k+1) => w.1 + w.2) e
  dsimp only at d
  rw [add_add_add_comm,add_add_add_comm (west y),ZModModule.add_self,
    ZModModule.add_self,add_zero,add_zero] at d
  have t := congrArg (window k 1) d
  simp only [Window.add,west,east,tail_cons] at t
  obtain rfl := delta_inj h t
  exact Prod.ext (add_left_cancel (congrArg Prod.fst e)) rfl

end PolylogExtractors.Shortfall

end

/-! ## Only opposite first bits contribute to a shifted pair -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

variable {k : ℕ} {p : Word (k+1) → ℝ}

theorem opposite_sum (h : 2 ≤ k) (hp : Source p k) :
    ∑ y, ∑ x, p (west x + y) * p (east x + y) ≤ 1/2 := by
  let V (x : Word (k+1)) := if x 0 = 0 then p x else 0
  let U (x : Word (k+1)) := if x 0 = 0 then 0 else p x
  let g (z : Word (k+1) × Word (k+1)) := V z.1 * U z.2 + U z.1 * V z.2
  have n (z) : 0 ≤ g z := by
    have a (x) : 0 ≤ V x := ite_nonneg (hp.1 x) le_rfl
    have b (x) : 0 ≤ U x := ite_nonneg le_rfl (hp.1 x)
    exact add_nonneg (mul_nonneg (a _) (b _)) (mul_nonneg (b _) (a _))
  have f (x : Word k) (y : Word (k+1)) :
      g (west x+y,east x+y) = p (west x+y) * p (east x+y) := by
    have l : (west x+y) 0 = y 0 := zero_add _
    have r : (east x+y) 0 = 1+y 0 := rfl
    rcases (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by
      decide) (y 0) with a | a <;> simp [g,U,V,l,r,a,ZModModule.add_self]
  let F (v : Word (k+1) × Word k) := (west v.2 + v.1,east v.2 + v.1)
  calc
    _ = ∑ z ∈ univ.image F, g z := by
      rw [sum_image (shifted_inj h).injOn,Fintype.sum_prod_type]
      simp only [f]
    _ ≤ ∑ z, g z := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => n z)
    _ ≤ 1/2 := by
      have a : ∑ x, V x + ∑ x, U x = 1 := by
        rw [← sum_add_distrib,← hp.2.1]
        exact sum_congr rfl fun x _ => by dsimp only [V,U]; split <;> simp
      rw [Fintype.sum_prod_type]
      simp only [g,sum_add_distrib,← mul_sum,← sum_mul]
      nlinarith [sq_nonneg ((∑ x, V x) - ∑ x, U x),congrArg (· ^ 2) a]

end PolylogExtractors.Shortfall

end

/-! ## The excess in one pair is bounded by a product -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

variable {k : ℕ} {p : Word (k+1) → ℝ}

theorem pair_cap {M a b v : ℝ} (hM : 0 < M) (i : 0 ≤ a) (j : 0 ≤ b)
    (u : a ≤ 1/M) (w : b ≤ 1/M) (t : 0 ≤ v ∧ v ≤ 1) :
    (a+b-1/M)*v ≤ M*(a*b) := by
  have a' := (le_div_iff₀ hM).mp u
  have b' := (le_div_iff₀ hM).mp w
  have d : a+b-1/M ≤ M*(a*b) := by
    rw [sub_le_comm,le_div_iff₀ hM]
    nlinarith only [mul_nonneg (sub_nonneg.mpr a') (sub_nonneg.mpr b')]
  exact (mul_le_mul_of_nonneg_right d t.1).trans (mul_le_of_le_one_right (by positivity) t.2)

theorem shift_upper (h : 2 ≤ k) (hp : Source p k) (y : Word (k+1))
    (T : Word k → ℝ) (u : ∀ z, 0 ≤ T z ∧ T z ≤ 1) :
    ∑ x, p x * (T (bucket k (x+y)) - avg T) ≤
      (2:ℝ)^k * ∑ s, p (west s+y) * p (east s+y) := by
  let l := Equiv.ofBijective cycle (Finite.injective_iff_bijective.mp (cycle_inj h))
  have a : avg T = ∑ s, 1/(2:ℝ)^k * T (cycle s) := by
    rw [avg,TV.card_real,← mul_sum,show (∑ s, T (cycle s)) = ∑ z, T z from l.sum_comp T]
    ring
  have e : (∑ x, p x*T (bucket k (x+y))) = ∑ x, p (x+y)*T (bucket k x) := by
    rw [← Equiv.sum_comp (Equiv.addRight y) (fun x => p x * T (bucket k (x+y)))]
    simp only [Equiv.coe_addRight,add_assoc,ZModModule.add_self,add_zero]
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hp.2.1,one_mul,e]
  rw [pair_sum h (fun x => p (x+y)*T (bucket k x)),a,← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [west_out,east_out,← add_mul,← sub_mul]
  exact pair_cap (by positivity) (hp.1 _) (hp.1 _) (hp.2.2 _) (hp.2.2 _) (u _)

end PolylogExtractors.Shortfall

end
