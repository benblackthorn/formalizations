module

public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Abel
public import PEHash

public section
noncomputable section

/-! # Additive differences of the field terms -/

section

namespace PolylogExtractors.Moore

variable {V W : Type} [AddCommGroup V] [AddCommGroup W]

/-- Additive difference in characteristic two. -/
@[expose] def step (h : V) (f : V → W) : V → W := fun x => f (x+h) + f x

/-- Directions are applied from left to right. -/
@[expose] def iter (hs : List V) (f : V → W) := hs.foldl (fun g h => step h g) f

theorem iter_nil (f : V → W) : iter [] f = f := rfl

theorem iter_cons (h : V) (hs : List V) (f : V → W) :
    iter (h :: hs) f = iter hs (step h f) := rfl

theorem iter_append (hs ks : List V) (f : V → W) :
    iter (hs ++ ks) f = iter ks (iter hs f) := by
  simp only [iter, List.foldl_append]

theorem comm_step (h k : V) (f : V → W) : step h (step k f) = step k (step h f) := by
  funext x
  simp only [step, add_right_comm x h k]
  abel

theorem iter_step (h : V) (hs : List V) (f : V → W) :
    iter hs (step h f) = step h (iter hs f) := by
  induction hs generalizing f with
  | nil => rfl
  | cons k hs ih => rw [iter_cons, iter_cons, comm_step k h, ih]

theorem iter_zero (hs : List V) : iter hs (0 : V → W) = 0 := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    have e : step h (0 : V → W) = 0 := by ext; simp [step]
    rw [iter_cons, e, ih]

theorem iter_add (hs : List V) (f g : V → W) :
    iter hs (fun x => f x + g x) = fun x => iter hs f x + iter hs g x := by
  induction hs generalizing f g with
  | nil => rfl
  | cons h hs ih =>
    have e : step h (fun x => f x + g x) = fun x => step h f x + step h g x := by
      funext x
      simp only [step]
      abel
    rw [iter_cons, e, ih, iter_cons, iter_cons]

theorem iter_sum {ι : Type} [Fintype ι] (hs : List V) (f : ι → V → W) :
    iter hs (fun x => ∑ i, f i x) = fun x => ∑ i, iter hs (f i) x := by
  induction hs generalizing f with
  | nil => rfl
  | cons h hs ih =>
    have e : step h (fun x => ∑ i, f i x) = fun x => ∑ i, step h (f i) x := by
      funext x
      simp only [step, Finset.sum_add_distrib]
    rw [iter_cons, e, ih (fun i => step h (f i))]
    rfl

theorem iter_apply {U : Type} [AddCommGroup U] (g : W → U)
    (hg : ∀ x y, g (x+y) = g x + g y) (hs : List V) (f : V → W) :
    iter hs (fun x => g (f x)) = fun x => g (iter hs f x) := by
  induction hs generalizing f with
  | nil => rfl
  | cons h hs ih =>
    have e : step h (fun x => g (f x)) = fun x => g (step h f x) := by
      funext x
      simp only [step, hg]
    rw [iter_cons, e, ih, iter_cons]

/-- Vanishing above a given additive degree. -/
@[expose] def Kills (d : ℕ) (f : V → W) : Prop := ∀ hs : List V, d < hs.length → iter hs f = 0

theorem kills_const [Module (ZMod 2) W] (c : W) :
    Kills 0 (fun _ : V => c) := by
  intro hs hh
  cases hs with
  | nil => simp at hh
  | cons h hs =>
    have e : step h (fun _ : V => c) = 0 := by funext x; exact ZModModule.add_self c
    rw [iter_cons, e, iter_zero]

variable [Module (ZMod 2) V]

theorem kills_aff (a : V →ₗ[ZMod 2] ZMod 2) (c : ZMod 2) :
    Kills 1 (fun x => a x + c) := by
  intro hs hh
  cases hs with
  | nil => simp at hh
  | cons h hs =>
    have e : step h (fun x => a x + c) = fun _ => a h := by
      funext x
      simp only [step, map_add]
      rw [show a x + a h + c + (a x + c) = a h + ((a x + c) + (a x + c)) by abel,
        ZModModule.add_self, add_zero]
    rw [iter_cons, e]
    exact kills_const _ hs (by simpa using hh)

variable {K : Type} [Field K] [Algebra (ZMod 2) K]

theorem step_mul (B : V →ₗ[ZMod 2] K) (b : K) (h : V) (f : V → K) :
    step h (fun x => (B x + b) * f x) =
      fun x => (B x + (b + B h)) * step h f x + B h * f x := by
  funext x
  simp only [step, map_add, mul_add, add_mul]
  abel_nf
  simp [two_smul, ZModModule.add_self]

theorem Kills.mul_aff {d : ℕ} {f : V → K} (hf : Kills d f) (B : V →ₗ[ZMod 2] K) (b : K) :
    Kills (d+1) (fun x => (B x + b) * f x) := by
  induction d generalizing f b with
  | zero =>
    intro hs hh
    cases hs with
    | nil => simp at hh
    | cons h hs =>
      have e : step h f = 0 := hf [h] (by simp)
      rw [iter_cons, step_mul, e]
      simp only [Pi.zero_apply, mul_zero, zero_add]
      rw [iter_apply (fun v => B h * v) (mul_add (B h)), hf hs (by simpa using hh)]
      funext x
      simp
  | succ d ih =>
    intro hs hh
    cases hs with
    | nil => simp at hh
    | cons h hs =>
      have e : Kills d (step h f) :=
        fun ts ht => hf (h :: ts) (by simpa using ht)
      have k : d+1 < hs.length := by simpa using hh
      rw [iter_cons, step_mul, iter_add, ih e _ hs k,
        iter_apply (fun v => B h * v) (mul_add (B h)), hf hs k]
      funext x
      simp

omit [Module (ZMod 2) V] in
theorem Kills.square {d : ℕ} {f : V → K} (hf : Kills d f) :
    Kills d (fun x => f x ^ 2) := by
  have e (x y : K) : (x+y)^2 = x^2 + y^2 := by
    rw [add_sq, two_mul, ZModModule.add_self, zero_mul, add_zero]
  intro hs hh
  rw [iter_apply (fun v => v ^ 2) e, hf hs hh]
  funext x
  simp

theorem kills_power (L : V →ₗ[ZMod 2] K) (l : K) (d : ℕ) :
    Kills d (fun x => (L x + l) ^ (2^d - 1 : ℕ)) := by
  induction d with
  | zero => simpa using (kills_const (V := V) (1 : K))
  | succ d ih =>
    have p : 2^(d+1) - 1 = (2^d - 1)*2+1 := by
      have : 0 < (2:ℕ)^d := by positivity
      rw [pow_succ]
      omega
    rw [p]
    simp only [pow_succ _ ((2^d - 1)*2), pow_mul, mul_comm _ (L _ + l)]
    exact ih.square.mul_aff L l

/-- A single kernel increment erases the affine offset of the coefficient. -/
theorem step_kernel (L B : V →ₗ[ZMod 2] K) (l b : K) {h : V} (hh : L h = 0) (n : ℕ) :
    step h (fun x => (B x + b) * (L x + l) ^ n) = fun x => B h * (L x + l) ^ n := by
  rw [step_mul]
  funext x
  simp only [step, map_add, hh, add_zero, ZModModule.add_self, mul_zero, zero_add]

theorem iter_pair (L B : V →ₗ[ZMod 2] K) (l b : K) {h k : V} (hh : L h = 0)
    (hk : L k = 0) (n : ℕ) (us vs : List V) :
    iter (us ++ h :: k :: vs) (fun x => (B x + b) * (L x + l) ^ n) = 0 := by
  rw [iter_append, iter_cons, iter_cons, ← iter_step, ← iter_step, step_kernel L B l b hh]
  have e : step k (fun x => B h * (L x + l) ^ n) = 0 := by
    funext x
    simp only [step, map_add, hk, add_zero, ZModModule.add_self, Pi.zero_apply]
  rw [e, iter_zero, iter_zero]

end PolylogExtractors.Moore

end

/-! ## Cauchy--Schwarz over the prescribed direction spaces -/

section

open Classical

namespace PolylogExtractors.Moore

variable {V : Type} [Fintype V]

/-- Signed mean of a binary function. -/
@[expose] def mean (f : V → ZMod 2) : ℝ := avg fun x => Bit.phase (f x)

theorem jensen_pow [Nonempty V] (n : ℕ) (f : V → ℝ) :
    avg f ^ (2^n : ℕ) ≤ avg fun x => f x ^ (2^n : ℕ) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ' 2 n, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg (avg f)) (Avg.square f) _).trans (ih (fun x => f x ^ 2))

variable [AddCommGroup V] [Module (ZMod 2) V]

theorem mean_sq (S : Submodule (ZMod 2) V) (f : V → ZMod 2) :
    mean f ^ 2 ≤ avg fun h : S => mean (step (h : V) f) := by
  let g (x : V) := avg fun h : S => Bit.phase (f (x + h))
  have tr (x : V) (k : S) : g (x + k) = g x := by
    unfold g
    rw [← Avg.reindex (Equiv.addLeft k) (fun h : S => Bit.phase (f (x + h)))]
    simp only [add_assoc]
    rfl
  have av : avg g = mean f := by
    unfold g
    rw [Avg.interchange]
    exact (Avg.cong (g := fun _ : S => mean f) fun h =>
      Avg.reindex (Equiv.addRight (h : V)) (fun x => Bit.phase (f x))).trans (Avg.const _)
  have slice (k : S) : avg (fun x => g x * Bit.phase (f (x + k))) =
      avg (fun x => g x * Bit.phase (f x)) := by
    rw [← Avg.reindex (Equiv.addRight (k : V)) (fun x => g x * Bit.phase (f x))]
    apply Avg.cong
    intro x
    change _ = g (x + k) * Bit.phase (f (x + k))
    rw [tr]
  calc
    mean f ^ 2 = avg g ^ 2 := by rw [av]
    _ ≤ avg (fun x => g x ^ 2) := Avg.square g
    _ = avg (fun x => avg (fun k : S => g x * Bit.phase (f (x + k)))) := by
      apply Avg.cong
      intro x
      rw [Avg.cmul, sq]
    _ = avg (fun x => g x * Bit.phase (f x)) := by
      rw [Avg.interchange]
      simp only [slice, Avg.const]
    _ = avg (fun h : S => mean (step (h : V) f)) := by
      unfold mean
      rw [Avg.interchange]
      apply Avg.cong
      intro x
      simp only [step, ← Bit.product, Avg.mulc]
      rfl

/-- Average over independent increments from a list of subspaces. -/
@[expose] def play : List (Submodule (ZMod 2) V) → (V → ZMod 2) → ℝ
  | [], f => mean f
  | S :: ss, f => avg fun h : S => play ss (step (h : V) f)

theorem play_le_one (ss : List (Submodule (ZMod 2) V)) (f : V → ZMod 2) :
    play ss f ≤ 1 := by
  induction ss generalizing f with
  | nil =>
    rw [play, mean]
    apply Avg.le
    intro x
    unfold Bit.phase sign
    split <;> norm_num
  | cons S ss ih =>
    rw [play]
    exact Avg.le fun _ => ih _

theorem mean_pow_le (ss : List (Submodule (ZMod 2) V)) (f : V → ZMod 2) :
    mean f ^ (2^ss.length : ℕ) ≤ play ss f := by
  induction ss generalizing f with
  | nil => simp [play]
  | cons S ss ih =>
    rw [List.length_cons, pow_succ' 2 ss.length, pow_mul, play]
    apply (pow_le_pow_left₀ (sq_nonneg _) (mean_sq S f) _).trans
    exact (jensen_pow ss.length _).trans (Avg.mono fun _ => ih _)

end PolylogExtractors.Moore

end

/-! ## The top difference by interpolation on the span of the labels -/

section

open Classical

namespace PolylogExtractors.Moore

open Finset Polynomial

variable {K A : Type} [Field K] [AddCommGroup A] [Fintype A]

/-- In Lagrange's formula the denominator is constant on a translated additive group. -/
theorem sum_power_ne (T : A →+ K) (ht : Function.Injective T) (z : K) :
    (∑ a, (z + T a) ^ (Fintype.card A - 1)) ≠ 0 := by
  let v (i : A) := z + T i
  have hv : Set.InjOn v (↑(univ : Finset A)) :=
    fun _ _ _ _ h => ht (add_left_cancel h)
  have hd (i : A) : (∏ j ∈ univ.erase i, (v i - v j)) =
      ∏ j ∈ univ.erase (0 : A), -T j := by
    refine prod_equiv (Equiv.subRight i) ?_ ?_
    · intro j
      simp [sub_eq_zero]
    · intro j _
      simp only [Equiv.subRight_apply, v, map_sub]
      abel
  have hp : ((X : K[X]) ^ (Fintype.card A - 1)).degree < #(univ : Finset A) := by
    rw [degree_X_pow, card_univ]
    exact_mod_cast Nat.sub_lt (Fintype.card_pos (α := A)) (by decide : 0 < 1)
  have h := Lagrange.coeff_eq_sum hv hp
  simp only [card_univ, coeff_X_pow_self, hd, eval_pow, eval_X, ← sum_div] at h
  intro he
  rw [show (∑ i, v i ^ (Fintype.card A - 1)) = 0 from he, zero_div] at h
  exact one_ne_zero h

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V] [Algebra (ZMod 2) K]

/-- The directions give an additive group of distinct label increments. -/
@[expose] def Good (L : V →ₗ[ZMod 2] K) (hs : List V) : Prop :=
  ∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A) (T : A →+ K),
    Fintype.card A = 2^hs.length ∧ Function.Injective T ∧
    ∀ (f : K → K) (x : V), iter hs (fun y => f (L y)) x = ∑ a, f (L x + T a)

theorem good_nil (L : V →ₗ[ZMod 2] K) : Good L [] := by
  refine ⟨Unit, inferInstance, inferInstance, 0, by simp, fun a b _ => Subsingleton.elim a b, ?_⟩
  intro f x
  simp [iter_nil]

theorem good_extend {L : V →ₗ[ZMod 2] K} {hs : List V} {h : V}
    (T : A →+ K) (hc : Fintype.card A = 2^hs.length) (ht : Function.Injective T)
    (hf : ∀ (f : K → K) (x : V), iter hs (fun y => f (L y)) x = ∑ a, f (L x + T a))
    (hh : ∀ i, L h ≠ T i) : Good L (hs ++ [h]) := by
  let U : A × ZMod 2 →+ K :=
    { toFun := fun p => T p.1 + p.2 • L h
      map_zero' := by simp
      map_add' := by
        intro p q
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]
        abel }
  have hn (i j : A) : T i + L h ≠ T j := by
    intro e
    apply hh (j-i)
    rw [map_sub, ← e, add_sub_cancel_left]
  refine ⟨A × ZMod 2, inferInstance, inferInstance, U, ?_, ?_, ?_⟩
  · simp [Fintype.card_prod, hc, ZMod.card, pow_succ]
  · rintro ⟨i,p⟩ ⟨j,q⟩ e
    change T i + p • L h = T j + q • L h at e
    rcases Bit.cases p with rfl | rfl <;> rcases Bit.cases q with rfl | rfl <;>
      simp only [zero_smul, add_zero, one_smul, add_left_inj, Prod.mk.injEq] at e ⊢
    · exact ⟨ht e, trivial⟩
    · exact (hn j i e.symm).elim
    · exact (hn i j e).elim
    · exact ⟨ht e, trivial⟩
  · intro f x
    have two : (univ : Finset (ZMod 2)) = {0,1} := by decide
    rw [iter_append, iter_cons, iter_nil]
    simp only [step, hf, map_add, Fintype.sum_prod_type, two]
    simp only [U, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sum_pair zero_ne_one,
      zero_smul, add_zero, one_smul, sum_add_distrib]
    rw [add_comm]
    simp only [add_assoc, add_comm (L h)]

theorem Good.power_ne {L : V →ₗ[ZMod 2] K} {hs : List V}
    (hg : Good L hs) (l : K) (x : V) :
    iter hs (fun y => (L y + l) ^ (2^hs.length - 1 : ℕ)) x ≠ 0 := by
  obtain ⟨A, _, _, T, hc, ht, hf⟩ := hg
  rw [hf (fun z => (z + l) ^ (2^hs.length - 1 : ℕ)) x]
  have g := sum_power_ne T ht (L x + l)
  rw [hc] at g
  simp only [add_right_comm (L x) _ l]
  exact g

end PolylogExtractors.Moore

end
