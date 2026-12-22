module

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import PEShortfallSampling

public section
noncomputable section

/-! # Independent marks on the objects -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

variable {Z : Type} {p : ℝ}

/-- Weight `f` on subsets of `T` by the product of `p` for each retained element and `1−p` for
each omission. -/
@[expose] def thin (p : ℝ) (T : Finset Z) (f : Finset Z → ℝ) :=
  ∑ D ∈ T.powerset, p^D.card * (1-p)^(T.card-D.card) * f D

theorem thin_mono (a : 0 ≤ p) (b : p ≤ 1) (T : Finset Z) {f g : Finset Z → ℝ}
    (h : ∀ D, f D ≤ g D) : thin p T f ≤ thin p T g := by
  have := sub_nonneg.mpr b
  exact sum_le_sum fun D _ => mul_le_mul_of_nonneg_left (h D) (by positivity)

theorem thin_add (p : ℝ) (T : Finset Z) (f g : Finset Z → ℝ) :
    thin p T (fun D => f D + g D) = thin p T f + thin p T g := by
  simp only [thin,mul_add,sum_add_distrib]

theorem thin_scale (p : ℝ) (T : Finset Z) (c : ℝ) (f : Finset Z → ℝ) :
    thin p T (fun D => c * f D) = c * thin p T f := by
  unfold thin
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem thin_avg {V : Type} [Fintype V] (p : ℝ) (T : Finset Z) (f : Finset Z → V → ℝ) :
    thin p T (fun D => avg (f D)) = avg fun v => thin p T (fun D => f D v) := by
  simp only [thin,Avg.sum,Avg.cmul]

theorem thin_insert {T : Finset Z} {x : Z} (hx : x ∉ T) (p : ℝ) (f : Finset Z → ℝ) :
    thin p (insert x T) f =
      (1-p)*thin p T f + p*thin p T (fun D => f (insert x D)) := by
  unfold thin
  rw [sum_powerset_insert hx,card_insert_of_notMem hx,mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl fun D h => ?_
    have := card_le_card (mem_powerset.mp h)
    rw [show T.card+1-D.card = T.card-D.card+1 by omega,pow_succ]
    ring
  refine sum_congr rfl fun D h => ?_
  rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp h) hx),Nat.succ_sub_succ,pow_succ]
  ring

theorem thin_sum (p : ℝ) (T : Finset Z) (w : Z → ℕ) (hw : ∀ z, w z ≤ 1)
    (f : ℕ → ℝ) :
    thin p T (fun D => f (∑ z ∈ D, w z)) = toss p (∑ z ∈ T, w z) f := by
  induction T using Finset.induction_on generalizing f with
  | empty => simp [thin,toss_zero]
  | @insert x T hx ih =>
    have h : thin p T (fun D => f (∑ z ∈ insert x D, w z)) =
        thin p T (fun D => f ((∑ z ∈ D, w z) + w x)) := by
      refine sum_congr rfl fun D h => ?_
      dsimp only
      rw [sum_insert (notMem_mono (mem_powerset.mp h) hx),add_comm (w x)]
    rw [thin_insert hx,sum_insert hx,add_comm (w x),h,ih]
    rcases (show w x = 0 ∨ w x = 1 by have := hw x; omega) with e|e
    · simp only [e,Nat.add_zero,ih]; ring
    rw [e,toss_step,ih (fun i => f (i+1))]

theorem thin_card (p : ℝ) (T : Finset Z) (f : ℕ → ℝ) :
    thin p T (fun D => f D.card) = toss p T.card f := by
  simpa only [sum_const,smul_eq_mul,mul_one] using thin_sum p T (fun _ => 1) (fun _ => le_rfl) f

end PolylogExtractors.Shortfall

end

/-! ## From deterministic multiplicities to thinned multiplicities -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

variable {Z Y : Type} [Fintype Y]

/-- Number of elements of T mapped to y by v. -/
@[expose] def copies (v : Z → Y) (T : Finset Z) (y : Y) :=
  ∑ i ∈ T, if v i = y then 1 else 0

theorem copies_total (v : Z → Y) (T : Finset Z) :
    ∑ y, copies v T y = T.card := by
  unfold copies
  rw [sum_comm]
  simp

omit [Fintype Y] in
theorem copies_one (v : Z → Y) (B : Finset Y) (π : Y ↪ Y) (z : Z) :
    (∑ y ∈ B, if v z = π y then 1 else 0 : ℕ) ≤ 1 := by
  rw [← sum_map B π (fun y => if v z = y then (1:ℕ) else 0)]
  rw [sum_ite_eq]
  split <;> simp

theorem compound (p q : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    toss p n (fun j => toss q j f) = toss (p*q) n f := by
  induction n generalizing f with
  | zero => simp [toss_zero]
  | succ n ih =>
    rw [toss_step,toss_step (p*q),ih]
    simp only [toss_step q,toss_add,toss_scale,ih]
    ring

/-- Error coefficient at deficit level `z` for a population of size `N`. In `second_draw` it
multiplies the expected size of the thinned set. -/
@[expose] def toll (z : ℝ) (N : ℕ) := 4*(1+Real.sqrt z)/N

theorem second_draw (N : 0 < Fintype.card Y) (v : Z → Y) (T : Finset Z)
    {z p : ℝ} (hz : 0 ≤ z) (a : 0 ≤ p) (b : p ≤ 1) (B : Finset Y) :
    toss (p*frac B) T.card (gap z) ≤
      avg (fun τ : Equiv.Perm Y => toss p (∑ y ∈ B, copies v T (τ y)) (gap z)) +
        toll z (Fintype.card Y) * (T.card*p) := by
  have h (D : Finset Z) := sample_set N B (copies v D) hz
  simp only [copies_total] at h
  have k (D : Finset Z) : toss (frac B) D.card (gap z) ≤
      avg (fun τ : Equiv.Perm Y => gap z (∑ y ∈ B, copies v D (τ y))) +
        toll z (Fintype.card Y) * D.card := by
    rw [toll,div_mul_eq_mul_div]
    exact h D
  have u := thin_mono a b T k
  rw [thin_card p T (fun j => toss (frac B) j (gap z)),compound,thin_add,thin_scale,
    thin_card p T (fun i => (i:ℝ)),toss_mean,
    thin_avg (V := Equiv.Perm Y) p T (fun D τ => gap z (∑ y ∈ B, copies v D (τ y)))] at u
  refine u.trans_eq (congrArg (· + _) (Avg.cong fun τ => ?_))
  have t (D : Finset Z) : (∑ y ∈ B, copies v D (τ y)) =
      (∑ i ∈ D, ∑ y ∈ B, if v i = τ y then 1 else 0) := sum_comm
  simp only [t]
  exact thin_sum _ T _ (copies_one v B τ.toEmbedding) _

end PolylogExtractors.Shortfall

end

/-! ## Counting one colour on a rectangle of independent samples -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- All pairs satisfying P, counted before sampling either coordinate. -/
@[expose] def objects (P : X → Y → Prop) :=
  (univ : Finset (X × Y)).filter fun w => P w.1 w.2

/-- Indicator of P at one pair, used to count selected cells. -/
@[expose] def cell (P : X → Y → Prop) (x : X) (y : Y) : ℕ := if P x y then 1 else 0

theorem one_col (P : X → Y → Prop) (y : Y) :
    copies Prod.snd (objects P) y = ∑ x, cell P x y := by
  unfold copies objects cell
  rw [sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single y]
  · simp
  · intro b _ he
    simp [he]
  simp

theorem obj_size (P : X → Y → Prop) :
    (objects P).card = ∑ x, ∑ y, cell P x y := by
  rw [← copies_total Prod.snd (objects P),sum_comm]
  exact sum_congr rfl fun y _ => one_col P y

theorem two_stage (P : X → Y → Prop) (A : Finset X) (B : Finset Y)
    (N : 0 < Fintype.card X) (M : 0 < Fintype.card Y) {z : ℝ} (hz : 0 ≤ z) :
    toss (frac A*frac B) (objects P).card (gap z) ≤
      avg (fun τ : Equiv.Perm Y => avg fun π : Equiv.Perm X =>
        gap z (∑ x ∈ A, ∑ y ∈ B, cell P (π x) (τ y))) +
      (toll z (Fintype.card X) * frac B + toll z (Fintype.card Y) * frac A) * (objects P).card := by
  have st := second_draw M Prod.snd (objects P) hz (frac_nn A) (frac_le A N) B
  let a (τ : Equiv.Perm Y) (x : X) := ∑ y ∈ B, cell P x (τ y)
  have eq (τ : Equiv.Perm Y) : (∑ x, a τ x) = ∑ y ∈ B, copies Prod.snd (objects P) (τ y) := by
    unfold a
    rw [sum_comm]
    exact sum_congr rfl fun y _ => (one_col P _).symm
  have key (τ : Equiv.Perm Y) := sample_set N A (a τ) hz
  simp only [eq] at key
  have u := Avg.mono key
  rw [Avg.add,Avg.div,Avg.cmul,draw_mean,copies_total] at u
  refine st.trans ((add_le_add_left u _).trans_eq ?_)
  unfold a toll
  ring

end PolylogExtractors.Shortfall

end

/-! ## Balancing output fibre sizes at their common integer mean -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

variable {p : ℝ}

theorem convex_toss (h : 0 ≤ p) (u : p ≤ 1) (z : ℝ) (n : ℕ) :
    toss p (n+1) (gap z) + toss p (n+1) (gap z) ≤ toss p n (gap z) + toss p (n+2) (gap z) := by
  rw [toss_succ p (n+1),toss_succ,toss_succ,← toss_add,← toss_add]
  apply toss_mono h u
  intro i
  have k := Urn.cross (z-(i:ℝ)) 1 1 zero_le_one zero_le_one
  have l : gap z (i+1) + gap z (i+1) ≤ gap z i + gap z (i+1+1) := by
    unfold gap
    simp only [Nat.cast_add,Nat.cast_one,← sub_sub]
    linarith only [k]
  unfold tick
  linear_combination p^2*l

theorem balance {I : Type} [Fintype I] {R : ℕ} (h : 0 ≤ p) (u : p ≤ 1)
    (z : ℝ) (b : I → ℕ) (v : ∑ i, b i = Fintype.card I * R) :
    Fintype.card I * toss p R (gap z) ≤ ∑ i, toss p (b i) (gap z) := by
  let f := fun n => toss p n (gap z)
  have t (i : I) : f R + ((b i:ℝ)-R) * (f (R+1)-f R) ≤ f (b i) :=
    Urn.support_aux (n := R+1+b i) _ (fun k _ => convex_toss h u z k) (by omega) (by omega)
  have k := sum_le_sum (s := univ) fun i _ => t i
  have l : (∑ i, ((b i:ℝ)-R)) = 0 := by
    rw [sum_sub_distrib,← Nat.cast_sum,v]
    simp
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← sum_mul,l,zero_mul,add_zero] at k
  exact k

theorem balance_err {I : Type} [Fintype I] {R : ℕ} (h : 0 ≤ p) (u : p ≤ 1)
    (z e : ℝ) (b : I → ℕ) (v : ∑ i, b i = Fintype.card I * R)
    (g : I → ℝ) (k : ∀ i, toss p (b i) (gap z) ≤ g i + e*b i) :
    Fintype.card I * (toss p R (gap z) - e*R) ≤ ∑ i, g i := by
  have a := (balance h u z b v).trans (sum_le_sum (s := univ) fun i _ => k i)
  rw [sum_add_distrib,← mul_sum,← Nat.cast_sum,v,Nat.cast_mul] at a
  linarith only [a]

end PolylogExtractors.Shortfall

end

/-! ## The finite deficit is Lipschitz in its mean -/

section

open Classical Finset

namespace PolylogExtractors.Shortfall

variable {p q z w : ℝ} {R : ℕ}

theorem compare_toss (h : 0 ≤ p) (v : p ≤ q) (u : q ≤ 1) (n : ℕ)
    {f : ℕ → ℝ} (t : Stops z f) :
    toss q n f ≤ toss p n f ∧ toss p n f ≤ toss q n f + n*(q-p) := by
  induction n generalizing f with
  | zero => simp [toss_zero]
  | succ n ih =>
    have lo (i : ℕ) : tick q f i ≤ tick p f i := by
      unfold tick
      linarith only [mul_nonneg (sub_nonneg.mpr v) (t.down i)]
    have hi (i : ℕ) : tick p f i ≤ tick q f i + (q-p) := by
      unfold tick
      linarith only [mul_le_mul_of_nonneg_left (t.unit i) (sub_nonneg.mpr v)]
    rw [toss_succ,toss_succ]
    have step := ih (t.tick (h.trans v) u)
    refine ⟨step.1.trans (toss_mono h (v.trans u) n lo), (toss_mono h (v.trans u) n hi).trans ?_⟩
    rw [toss_add,toss_const,Nat.cast_succ]
    linarith only [step.2]

theorem binLoss_eq (R : ℕ) (z : ℝ) : binLoss R z = toss (z/R) R (gap z) := rfl

theorem right_shift (n : 0 < R) (a : 0 ≤ z) (b : z ≤ w) (c : w ≤ R) :
    |binLoss R w - binLoss R z| ≤ w-z := by
  have nz : (0:ℝ) < R := by exact_mod_cast n
  have hp : 0 ≤ z/R := by positivity
  have v := div_le_div_of_nonneg_right b nz.le
  have hq := (div_le_one nz).mpr c
  have one (i : ℕ) : gap z i ≤ gap w i := max_le_max (by linarith) le_rfl
  have two (i : ℕ) : gap w i ≤ gap z i + (w-z) := by
    unfold gap pos
    exact max_le (by linarith only [le_max_left (z-i) 0])
      (by linarith only [b,le_max_right (z-i) 0])
  have first := (compare_toss hp v hq R (stop_gap w)).1.trans (toss_mono hp (v.trans hq) R two)
  rw [toss_add,toss_const] at first
  have second := (compare_toss hp v hq R (stop_gap z)).2.trans
    (add_le_add_left (toss_mono (hp.trans v) hq R one) _)
  rw [mul_sub,mul_div_cancel₀ _ nz.ne',mul_div_cancel₀ _ nz.ne'] at second
  rw [binLoss_eq,binLoss_eq,abs_le]
  constructor <;> linarith only [first,second]

theorem shift (n : 0 < R) (a : 0 ≤ z) (b : z ≤ R) (c : 0 ≤ w) (d : w ≤ R) :
    |binLoss R w - binLoss R z| ≤ |w-z| := by
  rcases le_total z w with h|h
  · exact (right_shift n a h d).trans (le_abs_self _)
  rw [abs_sub_comm,abs_sub_comm w]
  exact (right_shift n c h b).trans (le_abs_self _)

end PolylogExtractors.Shortfall

end

/-! ## Flat laws on labelled rows and disclosed columns -/

section

open Classical

namespace PolylogExtractors

namespace Urn

open Finset

variable {X : Type} [Fintype X] {s t i n R B j : ℕ} {μ : ℝ}

variable {Y I D E L : Type} [Fintype Y] [Fintype I] [Fintype D] [Fintype E]
  [Fintype L] {m k l u : ℕ} {size : I → ℕ}

theorem rows_card (size : I → ℕ) : Fintype.card (Steps size) = ∑ i, size i := by
  simp [Steps,Fintype.card_sigma]

/-- A block of a prescribed size, with a fixed enumeration. -/
@[expose] def block (x : Steps size ↪ X) (i : I) : Fin (size i) ↪ X :=
  ⟨fun a => x ⟨i,a⟩,fun _ _ h => by simpa using x.injective h⟩

/-- Uniform on the selected rows or columns when nonempty, zero otherwise. -/
@[expose] def law (x : I ↪ X) := flat (univ.map x)

theorem source (x : I ↪ X) (a : Fintype.card I = 2^k) : Source (law x) k :=
  from_flat (by simp [a])

theorem law_sum (x : I ↪ X) (f : X → ℝ) :
    ∑ a, law x a * f a = (∑ i, f (x i)) / Fintype.card I := by
  rw [law,flat_sum,sum_map,card_map,card_univ]

/-- Extend the report arbitrarily outside the first support. -/
@[expose] def lab [Inhabited I] (x : Steps size ↪ X) : X → I :=
  Function.extend x Sigma.fst (fun _ => default)

omit [Fintype X] [Fintype I] in
theorem lab_eq [Inhabited I] (x : Steps size ↪ X) (j : Steps size) :
    lab x (x j) = j.1 :=
  x.injective.extend_apply _ _ _

omit [Fintype X] in
theorem row_rank {A : X → Word u} :
    Allowed (fun x (_ : Y) => A x) 0 := by
  intro i
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ =>
    Matrix.vecMulVec (fun x => (sign (A x = i):ℂ)) (fun _ => 1),
    fun _ => zero_le_one,by simp,fun _ => ?_,?_⟩
  · rw [pow_zero]
    exact Matrix.rank_vecMulVec_le _ _
  intro x y
  simp [Matrix.vecMulVec]

omit [Fintype L] in
theorem gap_index {J : Type} [Fintype J] (x : I ↪ X) (y : J ↪ Y)
    (g : X → Y → L) (F : X → Y → Word m) (d : L) (z : Word m) :
    -TV.gap (law x) (law y) (fun _ _ => 1) g F d z =
      (∑ i, ∑ j, if g (x i) (y j) = d then
        1/(2:ℝ)^m - (if F (x i) (y j) = z then 1 else 0) else 0) /
        (Fintype.card I * (Fintype.card J:ℝ)) := by
  unfold TV.gap
  rw [← sum_neg_distrib]
  simp only [← sum_neg_distrib,mul_one]
  have r (a : X) (b : Y) :
      -(if g a b = d then law x a * law y b *
        ((if F a b = z then 1 else 0) - 1/(2:ℝ)^m) else 0) =
      law x a * (law y b * (if g a b = d then
        1/(2:ℝ)^m - (if F a b = z then 1 else 0) else 0)) := by
    split <;> ring
  simp only [r,← mul_sum,law_sum,← sum_div,div_mul_eq_div_div]
  ring

end Urn
end PolylogExtractors

end
