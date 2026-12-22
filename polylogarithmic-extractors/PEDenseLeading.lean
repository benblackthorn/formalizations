module

public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PEJointCellsCounts
import Mathlib.NumberTheory.Bertrand

public section
noncomputable section

/-! # The least prime used to label the poles -/

section

namespace PolylogExtractors.Dense.Poles
open Nat

private theorem available (n : ℕ) : ∃ p, n < p ∧ Nat.Prime p := by
  obtain ⟨p,h,hp⟩ := Nat.exists_infinite_primes (n+1)
  exact ⟨p,h,hp⟩

/-- Least prime greater than `n`. -/
def modulus (n : ℕ) := Nat.find (available n)

theorem large (n : ℕ) : n < modulus n := (Nat.find_spec (available n)).1

theorem prime (n : ℕ) : Nat.Prime (modulus n) := (Nat.find_spec (available n)).2

theorem modulus_le {n p : ℕ} (h : n < p) (hp : Nat.Prime p) : modulus n ≤ p :=
  Nat.find_min' (available n) ⟨h,hp⟩

theorem small (n : ℕ) : modulus n ≤ 2*(n+1) := by
  obtain ⟨p,hp,ha,hb⟩ := Nat.exists_prime_lt_and_le_two_mul (n+1) (by omega)
  exact (modulus_le (by omega) hp).trans hb

end PolylogExtractors.Dense.Poles

end

/-! ## Trial division and a polynomial counter for the least prime -/

section

namespace PolylogExtractors.Dense.Poles
open Finset Classical

variable {X : Type} {n : X → ℕ} {v : X → ℕ → ℕ} {f g : X → ℕ}
open Program

theorem trial (h : Small n v f) : Program n v (fun x => truth (Nat.Prime (f x))) := by
  have p := (Program.const 2).chooseLE h.index.p
    (((h.ix f).p.mod h.index.p).chooseEQ (.const 0) (.const 0) (.const 1)) (.const 1)
  have e := Program.forallTest h
    (p:=fun x i => 2 ≤ i.val → ¬i.val ∣ f x) (p.agree fun z => by
      simp only [truth,Nat.dvd_iff_mod_eq_zero]
      by_cases h₁ : 2 ≤ z.2.val <;> by_cases h₂ : f z.1 % z.2.val = 0 <;> simp [h₁,h₂])
  refine ((Program.const 2).chooseLE h.p e (.const 0)).agree fun x => ?_
  have eq : (∀ i : Fin (f x), 2 ≤ i.val → ¬i.val ∣ f x) ↔
      ∀ m, 2 ≤ m → m < f x → ¬m ∣ f x :=
    ⟨fun H m h₁ h₂ => H ⟨m,h₂⟩ h₁, fun H i hi => H _ hi i.isLt⟩
  by_cases hs : 2 ≤ f x <;> simp [truth,Nat.prime_def_lt',hs,eq]

theorem below (h : Small n v f) (e : Small n v g) :
    Program n v (fun x => truth (g x < modulus (f x))) := by
  let r := fun x => g x+1
  have s : Small n v r := e.add (.const 1)
  have p := (h.ix r).p.chooseLT s.index.p (trial s.index) (.const 0)
  have q := Program.existsTest s (p:=fun x i => f x < i.val ∧ Nat.Prime i.val)
    (p.agree fun z => by by_cases h' : f z.1 < z.2.val <;> simp [truth,h'])
  refine q.notTest.agree fun x => ?_
  have eq : (∃ i : Fin (r x), f x < i.val ∧ Nat.Prime i.val) ↔ modulus (f x) ≤ g x := by
    constructor
    · rintro ⟨i,hi,hp⟩
      exact (modulus_le hi hp).trans (Nat.le_of_lt_succ i.isLt)
    · intro hx
      exact ⟨⟨modulus (f x),Nat.lt_succ_of_le hx⟩,large _,prime _⟩
  simp only [eq,not_le]

theorem small_modulus (h : Small n v f) : Small n v (fun x => modulus (f x)) := by
  have r := (Small.const 2).mul (h.add (.const 1))
  refine ⟨?_, r.b.of_le fun _ => small _⟩
  refine (Program.rangeSum r (q:=fun x i => if i < modulus (f x) then 1 else 0)
    ((below (h.ix _) r.index).agree (fun z => by
      by_cases hh : z.2.val < modulus (f z.1) <;> simp [truth,hh]))).agree fun x => ?_
  have he : (range (2*(f x+1))).filter (fun i => i < modulus (f x)) =
      range (modulus (f x)) := by
    ext i
    simp only [mem_filter,mem_range]
    exact and_iff_right_of_imp fun hi => hi.trans_le (small _)
  rw [← sum_filter,he]
  simp

end PolylogExtractors.Dense.Poles

end

/-! ## A degree-two label with no mixed carries -/

section

namespace PolylogExtractors.Dense.Poles
open Finset Classical

/-- Spacing that prevents quadratic residues from carrying into the index. -/
@[expose] def step (D p : ℕ) := (2*D+2)*p

/-- Encode `i` in the high part and i² modulo p in the low part. -/
@[expose] def exponent (D p i : ℕ) := i^2%p + step D p*i

variable {D p r s i j u v : ℕ}

theorem step_pos (D : ℕ) (hp : 0 < p) : 0 < step D p := by unfold step;positivity

theorem below_step (D i : ℕ) (hp : 0 < p) : i^2%p < step D p :=
  (Nat.mod_lt _ hp).trans_le (Nat.le_mul_of_pos_left _ (by omega))

theorem recover (D i : ℕ) (hp : 0 < p) : exponent D p i / step D p = i := by
  rw [exponent,Nat.add_mul_div_left _ _ (step_pos D hp),Nat.div_eq_of_lt (below_step D i hp),
    zero_add]

theorem injective (D : ℕ) (hp : 0 < p) : Function.Injective (exponent D p) := by
  intro i j h
  rw [← recover D i hp, h, recover D j hp]

private theorem low (hp : 0 < p) (hr : r ≤ D) (hs : s ≤ D) (i j u : ℕ) :
    u^2%p + r*(i^2%p) + s*(j^2%p) < step D p := by
  unfold step
  have a := Nat.mod_lt (u^2) hp
  have b := Nat.mul_le_mul hr (Nat.mod_lt (i^2) hp).le
  have c := Nat.mul_le_mul hs (Nat.mod_lt (j^2) hp).le
  linarith

private theorem recover3 (hp : 0 < p) (hr : r ≤ D) (hs : s ≤ D) (i j u : ℕ) :
    (exponent D p u + r*exponent D p i + s*exponent D p j)/step D p =
      u+r*i+s*j := by
  have he : exponent D p u + r*exponent D p i + s*exponent D p j =
      u^2%p + r*(i^2%p) + s*(j^2%p) + step D p*(u+r*i+s*j) := by unfold exponent;ring
  rw [he,Nat.add_mul_div_left _ _ (step_pos D hp),Nat.div_eq_of_lt (low hp hr hs i j u),zero_add]

theorem pair_eq (hp : 0 < p) (hr : r ≤ D) (hs : s ≤ D)
    (h : exponent D p u + r*exponent D p i + s*exponent D p j =
      exponent D p v + r*exponent D p j + s*exponent D p i) :
    (u : ZMod p) - ((s:ZMod p)-r)*i = (v : ZMod p) - ((s:ZMod p)-r)*j ∧
    (u : ZMod p)^2 - ((s:ZMod p)-r)*(i:ZMod p)^2 =
      (v : ZMod p)^2 - ((s:ZMod p)-r)*(j:ZMod p)^2 := by
  have H := congrArg (· / step D p) h
  rw [recover3 hp hr hs,recover3 hp hr hs] at H
  have H₁ := congrArg (Nat.cast (R:=ZMod p)) H
  have H₂ := congrArg (Nat.cast (R:=ZMod p)) h
  simp only [exponent,step,Nat.cast_add,Nat.cast_mul,ZMod.natCast_mod,
    Nat.cast_pow,ZMod.natCast_self,mul_zero,zero_mul,add_zero] at H₁ H₂
  constructor
  · linear_combination H₁
  · linear_combination H₂

end PolylogExtractors.Dense.Poles

end

/-! ## Three collisions force a loop or a constant target -/

section

namespace PolylogExtractors.Dense.Poles
open Finset Classical

private theorem chord {K : Type} [Field K] {t i j u v : K} (ht : t ≠ 0) (h : i ≠ j)
    (h₁ : u-t*i = v-t*j) (h₂ : u^2-t*i^2 = v^2-t*j^2) :
    u+v = i+j := by
  apply mul_left_cancel₀ (mul_ne_zero ht (sub_ne_zero.mpr h))
  linear_combination h₂ - (u+v)*h₁

private theorem no_triple {K : Type} [Field K] {t i j k u v w : K}
    (h₂ : (2:K) ≠ 0) (ht : t ≠ 0) (h : i ≠ j) (h' : i ≠ k) (h'' : j ≠ k)
    (hij : u-t*i = v-t*j ∧ u^2-t*i^2 = v^2-t*j^2)
    (hik : u-t*i = w-t*k ∧ u^2-t*i^2 = w^2-t*k^2)
    (hjk : v-t*j = w-t*k ∧ v^2-t*j^2 = w^2-t*k^2) : u = i := by
  apply mul_left_cancel₀ h₂
  linear_combination (chord ht h hij.1 hij.2) + (chord ht h' hik.1 hik.2) -
    (chord ht h'' hjk.1 hjk.2)

theorem inj_cast {i j p : ℕ} (hi : i < p) (hj : j < p) :
    (i : ZMod p) = j → i = j :=
  fun h => by rw [← ZMod.val_natCast_of_lt hi,h,ZMod.val_natCast_of_lt hj]

variable {I : Type} [Fintype I] {x y : I → ℕ} {p D : ℕ}

/-- Loopless arrows on labels below p with distinct sources and indegree at most D. -/
structure Arrows (p D : ℕ) (x y : I → ℕ) : Prop where
  small : ∀ i, x i < p
  target : ∀ i, y i < p
  inj : Function.Injective x
  off : ∀ i, y i ≠ x i
  fibers : ∀ z, (univ.filter fun i => y i = z).card ≤ D

theorem Arrows.pairs [Fact (Nat.Prime p)] (hp : 2 < p)
    (h : Arrows p D x y) {S : Finset I} {t : ZMod p}
    (hc : ∀ i ∈ S, ∀ j ∈ S,
      (y i:ZMod p) - t*x i = (y j:ZMod p) - t*x j ∧
      (y i:ZMod p)^2 - t*(x i:ZMod p)^2 = (y j:ZMod p)^2 - t*(x j:ZMod p)^2) :
    S.card ≤ D+2 := by
  by_contra! he
  obtain ⟨a,b,c,ha,hb,hc',hab,hac,hbc⟩ := two_lt_card_iff.mp (by omega : 2 < S.card)
  by_cases ht : t = 0
  · have sub : S ⊆ univ.filter fun i => y i = y a := by
      intro i hi
      have e := (hc i hi a ha).1
      rw [ht,zero_mul,zero_mul,sub_zero,sub_zero] at e
      exact mem_filter.mpr ⟨mem_univ _,inj_cast (h.target i) (h.target a) e⟩
    have := (card_le_card sub).trans (h.fibers _)
    omega
  have h₂ : (2 : ZMod p) ≠ 0 := by
    have : ((2:ℕ):ZMod p) ≠ ((0:ℕ):ZMod p) :=
      fun e => (by decide : (2:ℕ) ≠ 0) (inj_cast hp (by omega) e)
    simpa using this
  have hne : Function.Injective (fun i => (x i : ZMod p)) :=
    fun i j e => h.inj (inj_cast (h.small i) (h.small j) e)
  exact h.off a (inj_cast (h.target a) (h.small a)
    (no_triple h₂ ht (hne.ne hab) (hne.ne hac) (hne.ne hbc)
      (hc a ha b hb) (hc a ha c hc') (hc b hb c hc')))

end PolylogExtractors.Dense.Poles

end

/-! ## Avoiding all ties in a cofactor expansion -/

section

namespace PolylogExtractors.Dense.Poles
open Finset Classical

variable {I J : Type} [Fintype I] {e : I → J → ℕ} {D : ℕ}

/-- Two distinct columns have equal translated exponents on at most D rows. -/
@[expose] def Separated (D : ℕ) (e : I → J → ℕ) :=
  ∀ j k, j ≠ k → ∀ c b : ℕ, (univ.filter (fun x => c + e x j = b + e x k)).card ≤ D

theorem Separated.sub {K : Type} (h : Separated D e) {f : K → J} (hf : Function.Injective f) :
    Separated D (fun x j => e x (f j)) :=
  fun _ _ hne => h _ _ (hf.ne hne)

variable [Fintype J]

theorem Separated.row (h : Separated D e) (hn : D*(Fintype.card J)^2 < Fintype.card I)
    (c : J → ℕ) : ∃ x, Function.Injective (fun j => c j + e x j) := by
  let S (a : J × J) := univ.filter (fun x =>
    a.1 ≠ a.2 ∧ c a.1 + e x a.1 = c a.2 + e x a.2)
  have hs (a : J × J) : (S a).card ≤ D := by
    by_cases he : a.1 = a.2
    · simp [S,he]
    simpa [S,he] using h _ _ he (c a.1) (c a.2)
  have hc : (univ.biUnion S).card < (univ : Finset I).card := by
    refine lt_of_le_of_lt (card_biUnion_le.trans (sum_le_sum fun a _ => hs a)) ?_
    rw [sum_const,card_univ,card_univ,smul_eq_mul,mul_comm,Fintype.card_prod,← pow_two]
    exact hn
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨x, fun {i j} he => by_contra fun hn => ?_⟩
  exact hx (mem_biUnion.mpr ⟨(i,j),mem_univ _,mem_filter.mpr ⟨mem_univ _,hn,he⟩⟩)

end PolylogExtractors.Dense.Poles

end

/-! ## Separation of the two polynomial column blocks -/

section

namespace PolylogExtractors.Dense.Poles
open Finset Classical

/-- Two column blocks indexed by monomial degrees zero through D. -/
abbrev Col (D : ℕ) := Fin (D+1) ⊕ Fin (D+1)

/-- Exponents encoding source pole powers alone and multiplied by the target pole. -/
@[expose] def column (D p x y : ℕ) : Col D → ℕ
  | .inl r => r.val*exponent D p x
  | .inr r => exponent D p y + r.val*exponent D p x

theorem col_card (D : ℕ) : Fintype.card (Col D) = 2*D+2 := by simp [Col];omega

namespace Arrows
variable {I : Type} [Fintype I] {x y : I → ℕ} {p D : ℕ}

private theorem unique {f z : I → ℕ} (hf : Function.Injective f)
    (a b r s : ℕ) (hrs : r ≠ s) :
    (univ.filter fun i => a + (z i+r*f i) = b + (z i+s*f i)).card ≤ D+2 := by
  refine le_trans (card_le_one.mpr ?_) (by omega)
  intro i hi j hj
  have e₁ := (mem_filter.mp hi).2
  have e₂ := (mem_filter.mp hj).2
  apply hf
  rcases hrs.lt_or_gt with hr|hr
  · obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le hr.le
    have hp : 0 < c := by omega
    subst s
    apply Nat.eq_of_mul_eq_mul_left hp
    linarith
  · obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le hr.le
    have hp : 0 < c := by omega
    subst r
    apply Nat.eq_of_mul_eq_mul_left hp
    linarith

private theorem cross [Fact (Nat.Prime p)] (hp : 2 < p) (h : Arrows p D x y)
    (a b : ℕ) (r s : Fin (D+1)) :
    (univ.filter fun i => a + (exponent D p (y i)+r.val*exponent D p (x i)) =
      b+s.val*exponent D p (x i)).card ≤ D+2 := by
  refine h.pairs hp (t:=(s.val:ZMod p)-r.val) ?_
  intro i hi j hj
  have e₁ := (mem_filter.mp hi).2
  have e₂ := (mem_filter.mp hj).2
  refine pair_eq (D:=D) (by omega) (Nat.le_of_lt_succ r.isLt) (Nat.le_of_lt_succ s.isLt) ?_
  omega

theorem separated [Fact (Nat.Prime p)] (hp : 2 < p) (h : Arrows p D x y) :
    Separated (D+2) (fun i => column D p (x i) (y i)) := by
  have hf := (injective D (by omega : 0<p)).comp h.inj
  intro j k hj a b
  rcases j with r|r <;> rcases k with s|s
  · have e : r.val ≠ s.val := fun hh => hj (congrArg Sum.inl (Fin.ext hh))
    refine le_trans (card_le_card ?_) (unique (D:=D) (z:=fun _ => 0) hf a b _ _ e)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, by rw [zero_add,zero_add];exact (mem_filter.mp hi).2⟩
  · refine le_trans (card_le_card ?_) (h.cross hp b a s r)
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.symm⟩
  · exact h.cross hp a b r s
  · have e : r.val ≠ s.val := fun hh => hj (congrArg Sum.inr (Fin.ext hh))
    exact unique (z:=fun i => exponent D p (y i)) hf a b _ _ e

end Arrows

end PolylogExtractors.Dense.Poles

end

/-! ## A unique leading power produces a nonvanishing minor -/

section

namespace PolylogExtractors.Dense.Poles
open Polynomial Finset Classical

variable {J I : Type} [Fintype J] [Fintype I] {n D : ℕ}

private theorem leading (P : J → (ZMod 2)[X]) (e : J → ℕ)
    (hn : ∃ j, P j ≠ 0) (he : Function.Injective (fun j => (P j).natDegree + e j)) :
    (∑ j, P j * X ^ e j) ≠ 0 := by
  let S := univ.filter (fun j => P j ≠ 0)
  obtain ⟨k,hk⟩ := hn
  obtain ⟨i,hi,ht⟩ := exists_max_image S (fun j => (P j).natDegree+e j)
    ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  let d := (P i).natDegree + e i
  have hc : (∑ j, P j * X ^ e j).coeff d ≠ 0 := by
    rw [finsetSum_coeff,sum_eq_single_of_mem i (mem_univ _)]
    · change (P i * X^e i).coeff ((P i).natDegree + e i) ≠ 0
      rw [coeff_mul_X_pow]
      exact leadingCoeff_ne_zero.mpr (mem_filter.mp hi).2
    intro j _ hj
    by_cases h : P j = 0
    · simp [h]
    have hu : (P j).natDegree + e j < d :=
      lt_of_le_of_ne (ht j (mem_filter.mpr ⟨mem_univ _,h⟩)) (he.ne hj)
    exact coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_mul_X_pow])
  exact fun h => hc (by rw [h,coeff_zero])

/-- Square matrix of binary monomials on the rows selected by `r`. -/
@[expose] def minor (e : I → Fin n → ℕ) (r : Fin n → I) :
    Matrix (Fin n) (Fin n) (ZMod 2)[X] :=
  Matrix.of (fun i j => X ^ e (r i) j)

theorem independent {e : I → Fin n → ℕ} (h : Separated D e) (hn : D*n^2 < Fintype.card I) :
    ∃ r : Fin n → I, (minor e r).det ≠ 0 := by
  induction n with
  | zero => exact ⟨Fin.elim0,by simp⟩
  | succ n ih =>
    let f : I → Fin n → ℕ := fun i j => e i j.succ
    obtain ⟨r,hr⟩ := ih (e:=f) (h.sub (Fin.succ_injective n)) (lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) _)) hn)
    let C (k : Fin (n+1)) := (-1 : (ZMod 2)[X])^k.val *
      (minor (fun i j => e i (k.succAbove j)) r).det
    have hc : C 0 ≠ 0 := by
      simpa only [C,Fin.val_zero,pow_zero,one_mul,Fin.succAbove_zero] using hr
    obtain ⟨x,hx⟩ := h.row (by simpa using hn) (fun k => (C k).natDegree)
    refine ⟨Fin.cons x r, ?_⟩
    rw [Matrix.det_succ_row_zero]
    convert leading C (e x) ⟨0,hc⟩ hx using 1
    refine sum_congr rfl fun k _ => ?_
    have he : (minor e (Fin.cons x r)).submatrix Fin.succ k.succAbove =
        minor (fun i j => e i (k.succAbove j)) r := by
      ext i j
      simp only [minor, Matrix.submatrix_apply, Matrix.of_apply, Fin.cons_succ]
    rw [he,mul_right_comm]
    simp only [minor, Matrix.of_apply, Fin.cons_zero,C]

end PolylogExtractors.Dense.Poles

end
