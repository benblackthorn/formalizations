module

public import Mathlib.Algebra.Polynomial.Eval.Degree
public import PEDenseLeading
public import PEDenseLengths
import Mathlib.LinearAlgebra.Matrix.Adjugate

public section
noncomputable section

/-! # Specialization of a nonzero minor inside the tower -/

section

namespace PolylogExtractors.Dense.Poles
open Polynomial Finset Classical

variable {I J : Type} [Fintype I] [Fintype J] {n B D : ℕ}

omit [Fintype I] in
theorem minor_deg {e : I → Fin n → ℕ} (r : Fin n → I) (hb : ∀ i j, e i j ≤ B) :
    (minor e r).det.natDegree ≤ n*B := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ =>
    (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  refine (sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin n))) => ?_).trans
    (b := ∑ _ : Fin n, B) (by simp)
  rw [minor,Matrix.of_apply,natDegree_X_pow]
  exact hb _ _

theorem fin_relation (v : Binary.View) {e : I → Fin n → ℕ} (h : Separated D e)
    (hb : ∀ i j, e i j ≤ B) (hw : n*B < v.width) {c : Fin n → v.F}
    (hn : ∃ j, c j ≠ 0) (he : ∀ i, ∑ j, v.θ^(e i j) * c j = 0) :
    Fintype.card I ≤ D*n^2 := by
  by_contra! ht
  obtain ⟨r,hr⟩ := independent h ht
  have hu := v.free _ hr ((minor_deg r hb).trans_lt hw)
  rw [AlgHom.map_det] at hu
  obtain ⟨j,hj⟩ := hn
  refine hu (Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors
    (v := c) ?_ (mem_nonZeroDivisors_of_ne_zero hj))
  funext i
  change ∑ j, aeval v.θ ((X : (ZMod 2)[X])^(e (r i) j)) * c j = 0
  simpa only [map_pow, aeval_X] using he (r i)

theorem relation (v : Binary.View) {e : I → J → ℕ} (h : Separated D e)
    (hb : ∀ i j, e i j ≤ B) (hw : Fintype.card J*B < v.width) {c : J → v.F}
    (hn : ∃ j, c j ≠ 0) (he : ∀ i, ∑ j, v.θ^(e i j) * c j = 0) :
    Fintype.card I ≤ D*(Fintype.card J)^2 := by
  let f := (Fintype.equivFin J).symm
  refine fin_relation v (h.sub f.injective) (fun i j => hb i (f j)) hw
    (c:=fun j => c (f j)) ?_ ?_
  · obtain ⟨j,hj⟩ := hn
    exact ⟨f.symm j,by rwa [f.apply_symm_apply]⟩
  intro i
  exact (Equiv.sum_comp f (fun j => v.θ^e i j * c j)).trans (he i)

end PolylogExtractors.Dense.Poles

end

/-! ## Explicit poles indexed by small integers -/

section

namespace PolylogExtractors.Dense.Poles
open Polynomial Finset Classical

/-- A degree cap for every binary polynomial used in the minors, per squared list size. -/
@[expose] def cost (D : ℕ) := (2*D+2)*(D+1)*(2*D+2)*(4*(D+1))
/-- Pole incidence bound for nonconstant, nonidentity rational maps of degree at most D. -/
@[expose] def limit (D : ℕ) := (D+2)*(2*D+2)^2 + (D+1)
/-- Least prime exceeding m + 2D for the pole exponents. -/
@[expose] def primeFor (D m : ℕ) := modulus (m+2*D)
/-- Pole obtained by raising θ to the exponent encoding index `i`. -/
@[expose] def point (v : Binary.View) (D m : ℕ) (i : Fin m) : v.F :=
  v.θ ^ exponent D (primeFor D m) i.val

variable {D m : ℕ} {v : Binary.View}

/-- Positive degree and list size with all minor degrees below `v.width`. -/
structure Room (v : Binary.View) (D m : ℕ) : Prop where
  positive : 1 ≤ D
  size : 1 ≤ m
  enough : cost D*m^2 < v.width

namespace Room

variable (h : Room v D m)
include h

theorem prime_gt : m < primeFor D m := lt_trans (by have := h.positive;omega) (large (m+2*D))

theorem big : 2 < primeFor D m := by
  have := large (m+2*D)
  have := h.positive
  unfold primeFor
  omega

theorem count :
    (2*D+2)*((D+1)*(step D (primeFor D m)*m)) < v.width := by
  have hb : primeFor D m ≤ 4*(D+1)*m := by
    have hm := h.size
    refine (small _).trans ?_
    nlinarith
  refine lt_of_le_of_lt ?_ h.enough
  unfold cost step
  calc
    _ ≤ (2*D+2)*((D+1)*((2*D+2)*(4*(D+1)*m)*m)) := by gcongr
    _ = _ := by ring

theorem exp_lt (i : Fin m) :
    exponent D (primeFor D m) i.val < step D (primeFor D m)*m := by
  have hp := lt_trans (by decide : 0<2) h.big
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left _ (show i.val+1 ≤ m from i.isLt))
  rw [Nat.mul_succ,add_comm _ (step ..),exponent]
  exact Nat.add_lt_add_right (below_step _ _ hp) _

theorem inject : Function.Injective (point v D m) := by
  intro i j he
  let e := exponent D (primeFor D m)
  have bound (r : Fin m) : e r < v.width := (h.exp_lt r).trans_le
    ((Nat.le_mul_of_pos_left _ (by omega : 0 < D+1)).trans
      ((Nat.le_mul_of_pos_left _ (by omega : 0<2*D+2)).trans h.count.le))
  have eq : (X : (ZMod 2)[X])^e i = X^e j := by
    by_contra hn
    refine v.free _ (sub_ne_zero.mpr hn) (natDegree_sub_le .. |>.trans_lt ?_) ?_
    · rw [natDegree_X_pow,natDegree_X_pow]
      exact max_lt (bound _) (bound _)
    · rw [map_sub,map_pow,map_pow,aeval_X,sub_eq_zero]
      exact he
  exact Fin.ext (injective D (by have := h.big;omega : 0<primeFor D m)
    (by simpa only [natDegree_X_pow] using congrArg Polynomial.natDegree eq))

end Room

end PolylogExtractors.Dense.Poles

end

/-! ## Few nonloop arrows satisfy one common rational relation -/

section

namespace PolylogExtractors.Dense.Poles
open Polynomial Finset Classical

variable {D m : ℕ} {v : Binary.View}

/-- Coefficients of `P` and `W` through degree D in separate column blocks. -/
@[expose] def coeffs (P W : v.F[X]) : Col D → v.F
  | .inl i => P.coeff i
  | .inr i => W.coeff i

theorem expansion (i j : Fin m) {P W : v.F[X]}
    (hp : P.natDegree ≤ D) (hw : W.natDegree ≤ D) :
    ∑ k : Col D, v.θ ^ column D (primeFor D m) i j k * coeffs P W k =
      eval (point v D m i) P + point v D m j * eval (point v D m i) W := by
  rw [Fintype.sum_sum_type,eval_eq_sum_range' (Nat.lt_succ_of_le hp),
    eval_eq_sum_range' (Nat.lt_succ_of_le hw),← Fin.sum_univ_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range,mul_sum]
  congr 1
  · refine sum_congr rfl fun r _ => ?_
    simp only [column,coeffs,point,pow_mul]
    rw [← pow_mul, mul_comm r.val, pow_mul, mul_comm]
  · refine sum_congr rfl fun r _ => ?_
    simp only [column,coeffs,point,pow_add]
    rw [mul_comm r.val,pow_mul]
    ring

namespace Room

variable (h : Room v D m)
include h

theorem column_le (i j : Fin m) (c : Col D) :
    column D (primeFor D m) i j c ≤ (D+1)*(step D (primeFor D m)*m) := by
  rcases c with r|r
  · exact Nat.mul_le_mul r.isLt.le (h.exp_lt i).le
  rw [column,add_mul,one_mul,add_comm]
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.le_of_lt_succ r.isLt) (h.exp_lt i).le)
    (h.exp_lt j).le

theorem arrows {I : Type} [Fintype I] {x y : I → Fin m}
    {P W : v.F[X]} (hp : P.natDegree ≤ D) (hw : W.natDegree ≤ D) (hw' : W ≠ 0)
    (ha : Arrows (primeFor D m) D (fun i => (x i).val) (fun i => (y i).val))
    (he : ∀ i, eval (point v D m (x i)) P =
      point v D m (y i) * eval (point v D m (x i)) W) :
    Fintype.card I ≤ (D+2)*(2*D+2)^2 := by
  let _ : Fact (Nat.Prime (primeFor D m)) := ⟨prime _⟩
  rw [← col_card]
  refine relation v (ha.separated h.big) (fun i c => h.column_le (x i) (y i) c)
    (by rw [col_card]; exact h.count) (c:=coeffs P W) ?_ ?_
  · exact ⟨.inr ⟨W.natDegree,Nat.lt_succ_of_le hw⟩,leadingCoeff_ne_zero.mpr hw'⟩
  intro i
  rw [expansion (x i) (y i) hp hw,he,CharTwo.add_self_eq_zero]

end Room

end PolylogExtractors.Dense.Poles

end

/-! ## A uniform incidence bound for rational maps -/

section

namespace PolylogExtractors.Dense.Poles
open Polynomial Finset Classical

variable {F I : Type} [Field F] {D m : ℕ}

theorem fiber_count {U W : F[X]} (hp : U.natDegree ≤ D) (hw : W.natDegree ≤ D)
    {z : F} (hc : U ≠ C z * W) {x : I → F} (hi : Function.Injective x) {S : Finset I}
    (he : ∀ i ∈ S, eval (x i) U = z*eval (x i) W) : S.card ≤ D := by
  rw [← card_image_of_injective _ hi]
  refine le_trans (card_le_degree_of_subset_roots (p:=U - C z*W) ?_)
    (natDegree_sub_le .. |>.trans (max_le hp ((natDegree_C_mul_le ..).trans hw)))
  intro u hu
  obtain ⟨i,h,rfl⟩ := mem_image.mp (show u ∈ S.image x from hu)
  rw [mem_roots (sub_ne_zero.mpr hc),IsRoot.def,eval_sub,eval_mul,eval_C,sub_eq_zero]
  exact he i h

theorem fixed_count {U W : F[X]} (hp : U.natDegree ≤ D) (hw : W.natDegree ≤ D)
    (hc : U ≠ X * W) {x : I → F} (hi : Function.Injective x) {S : Finset I}
    (he : ∀ i ∈ S, eval (x i) U = x i*eval (x i) W) : S.card ≤ D+1 := by
  rw [← card_image_of_injective _ hi]
  refine le_trans (card_le_degree_of_subset_roots (p:=U - X*W) ?_)
    (natDegree_sub_le .. |>.trans (max_le (by omega) (natDegree_mul_le.trans ?_)))
  · intro u hu
    obtain ⟨i,h,rfl⟩ := mem_image.mp (show u ∈ S.image x from hu)
    rw [mem_roots (sub_ne_zero.mpr hc),IsRoot.def,eval_sub,eval_mul,eval_X,sub_eq_zero]
    exact he i h
  rw [natDegree_X]; omega

/-- For a nonconstant map other than the identity, few source indices have a target
in the family. Count each source index once, even at a common zero. -/
@[expose] def Sparse (D L : ℕ) (P : Fin m → F) : Prop :=
  ∀ U W : F[X], U.natDegree ≤ D → W.natDegree ≤ D → W ≠ 0 →
    (∀ z, U ≠ C z * W) → U ≠ X*W →
    (univ.filter fun i => ∃ j, eval (P i) U = P j * eval (P i) W).card ≤ L

namespace Room
variable {v : Binary.View} (h : Room v D m)
include h

theorem sparse : Sparse D (limit D) (point v D m) := by
  intro U W hp hw hw' hc hn
  let P := point v D m
  let S := univ.filter fun i => ∃ j, eval (P i) U = P j * eval (P i) W
  let f (i) := eval (P i) U = P i * eval (P i) W
  have hf : (S.filter f).card ≤ D+1 :=
    fixed_count hp hw hn h.inject (fun _ hi => (mem_filter.mp hi).2)
  let A := S.filter fun i => ¬f i
  let x : A → Fin m := fun i => i.val
  have he (i : A) : ∃ j, eval (P (x i)) U = P j * eval (P (x i)) W :=
    (mem_filter.mp (mem_filter.mp i.property).1).2
  choose y hy using he
  have ha : Arrows (primeFor D m) D (fun i => (x i).val) (fun i => (y i).val) := by
    refine ⟨fun i => (x i).isLt.trans h.prime_gt,fun i => (y i).isLt.trans h.prime_gt,
      fun _ _ e => Subtype.ext (Fin.ext e), ?_,?_⟩
    · intro i ei
      have hi := hy i
      rw [Fin.ext ei] at hi
      exact (mem_filter.mp i.property).2 hi
    intro z
    by_cases hz : z < m
    · refine fiber_count hp hw (hc (P ⟨z,hz⟩)) (h.inject.comp (show Function.Injective x
        from fun _ _ e => Subtype.ext e)) ?_
      intro i hi
      have e : y i = ⟨z,hz⟩ := Fin.ext (mem_filter.mp hi).2
      exact (hy i).trans (by rw [e];rfl)
    have he' (i : A) : (y i).val ≠ z := fun e => hz (e ▸ (y i).isLt)
    simp [he']
  have ht := h.arrows hp hw hw' ha hy
  rw [Fintype.card_coe] at ht
  change S.card ≤ _
  rw [← card_filter_add_card_filter_not f,add_comm]
  exact Nat.add_le_add ht hf

end Room

end PolylogExtractors.Dense.Poles

end

/-! ## The three reciprocal seeds in the binary field representation -/

section

namespace PolylogExtractors.Dense.Seed
open Binary Finset Classical

variable {v : View} {n d m : ℕ}

theorem embed_eq (v : View) (x : Word n) : embed v x = v.coord.symm (window v.len 0 x) := by
  rw [embed,View.read,Window.as_word,pow_zero,Nat.div_one]

theorem embed_add (v : View) (x y : Word n) : embed v (x+y) = embed v x+embed v y := by
  rw [embed_eq,embed_eq,embed_eq,Window.add,map_add]

theorem embed_inj (hv : n ≤ v.len) : Function.Injective (embed (n:=n) v) := by
  intro x y h
  rw [embed_eq,embed_eq,v.coord.symm.injective.eq_iff] at h
  funext i
  have ht := congrFun h ⟨i.val,i.isLt.trans_le hv⟩
  simpa only [window,Nat.zero_add,Window.get] using ht

/-- First `d` binary coordinates of the sum of field reciprocals. -/
@[expose] def raw (v : View) (d : ℕ) (z : Fin m → v.F) : Word d :=
  window d 0 (v.coord (∑ i, (z i)⁻¹))

/-- Reciprocal seed with the embedded input translated by each pole. -/
@[expose] def shifted (v : View) (d : ℕ) (P : Fin m → v.F) (x : Word n) :=
  raw v d (fun i => embed v x + P i)

/-- First `d` coordinates of the embedded input's field inverse. -/
@[expose] def one (R d : ℕ) (x : Word n) :=
  shifted (menu n R) d (fun _ : Fin 1 => 0) x

/-- Reciprocal seed using `m` explicit poles for degree bound `D`. -/
@[expose] def many (R d D m : ℕ) (x : Word n) :=
  shifted (menu n R) d (Poles.point (menu n R) D m) x

/-- Field element encoded by 2^n, outside the input image when n < `v.len`. -/
@[expose] def outside (v : View) (n : ℕ) : v.F := v.read (2^n)

/-- Reciprocal seed with denominators y + Pᵢ(x + `outside v n`) in field coordinates. -/
@[expose] def paired (v : View) (d : ℕ) (P : Fin m → v.F) (x y : Word n) :=
  raw v d (fun i => embed v y + P i * (embed v x + outside v n))

/-- One more pole than the degree-one incidence bound. -/
abbrev pairCount := Poles.limit 1 + 1

/-- Two-input reciprocal seed using degree-one poles and an extra embedding bit. -/
@[expose] def pairs (R d : ℕ) (x y : Word n) :=
  paired (menu (n+1) R) d (Poles.point (menu (n+1) R) 1 pairCount) x y

theorem outside_ne (h : n < v.len) (x : Word n) : embed v x + outside v n ≠ 0 := by
  intro he
  have e : embed v x = outside v n := add_right_cancel (he.trans (CharTwo.add_self_eq_zero _).symm)
  have a := congrArg v.code e
  simp only [embed,outside,View.read,View.code,LinearEquiv.apply_symm_apply,Place.number_word] at a
  have b := Place.number_bound x
  have c : 2^n < 2^v.len := Nat.pow_lt_pow_right (by decide) h
  rw [Nat.mod_eq_of_lt (b.trans c),Nat.mod_eq_of_lt c] at a
  exact b.ne a

end PolylogExtractors.Dense.Seed

end

/-! ## Rectangles of exponents in an ordinary polynomial -/

section

namespace PolylogExtractors.Dense.Weil
open Polynomial Finset

variable {F : Type*} [Field F] {Q a b d e : ℕ} {p q : F[X]}

/-- The support uses exponents i+Qj in an a by b rectangle. -/
@[expose] def Box (Q a b : ℕ) (p : F[X]) : Prop :=
  ∀ k : ℕ, p.coeff k ≠ 0 → ∃ i < a, ∃ j < b, k = i + Q*j

namespace Box

theorem mono (hp : Box Q a b p) (ha : a ≤ d) (hb : b ≤ e) : Box Q d e p := by
  intro k hk
  obtain ⟨i,hi,j,hj,rfl⟩ := hp k hk
  exact ⟨i,hi.trans_le ha,j,hj.trans_le hb,rfl⟩

theorem zero : Box Q a b (0 : F[X]) := by simp [Box]

theorem add (hp : Box Q a b p) (hq : Box Q a b q) : Box Q a b (p+q) := by
  intro k hk
  by_cases h : p.coeff k = 0
  · rw [coeff_add, h, zero_add] at hk
    exact hq k hk
  exact hp k h

theorem sub (hp : Box Q a b p) (hq : Box Q a b q) : Box Q a b (p-q) := by
  intro k hk
  by_cases h : p.coeff k = 0
  · rw [coeff_sub, h, zero_sub, neg_ne_zero] at hk
    exact hq k hk
  exact hp k h

theorem mul (hp : Box Q a b p) (hq : Box Q (d+1) (e+1) q) : Box Q (a+d) (b+e) (p*q) := by
  intro k hk
  rw [coeff_mul] at hk
  obtain ⟨⟨u,v⟩,hu,hv⟩ := exists_ne_zero_of_sum_ne_zero hk
  obtain ⟨i,hi,j,hj,ei⟩ := hp u (left_ne_zero_of_mul hv)
  obtain ⟨r,hr,s,hs,er⟩ := hq v (right_ne_zero_of_mul hv)
  have he : u+v = k := mem_antidiagonal.mp hu
  exact ⟨i+r,by omega,j+s,by omega,by rw [← he, ei, er, Nat.mul_add]; omega⟩

theorem one : Box Q 1 1 (1 : F[X]) := by
  intro k hk
  have t : k = 0 := by
    by_contra hn
    exact hk (by simp [coeff_one, hn])
  exact ⟨0,by decide,0,by decide,by simp [t]⟩

theorem pow (hp : Box Q (a+1) (b+1) p) (r : ℕ) :
    Box Q (r*a+1) (r*b+1) (p^r) := by
  induction r with
  | zero => simpa using (one (Q := Q) (F := F))
  | succ r ih =>
    rw [pow_succ, Nat.succ_mul, Nat.succ_mul]
    exact (ih.mul hp).mono (by omega) (by omega)

theorem sum {ι : Type*} {S : Finset ι} {f : ι → F[X]} (h : ∀ i ∈ S, Box Q a b (f i)) :
    Box Q a b (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | @insert i S hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

end Box

end PolylogExtractors.Dense.Weil

end
