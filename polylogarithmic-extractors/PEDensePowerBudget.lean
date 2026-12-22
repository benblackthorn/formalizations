module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Data.Nat.Basic
public import PEDenseBox

public section
noncomputable section

/-! # Rectangles for the Frobenius substitution -/

section

namespace PolylogExtractors.Dense.Weil
open Polynomial Finset

variable {F : Type*} [Field F] {Q a b : ℕ} {p : F[X]}

theorem Box.degree (hp : Box Q a b p) : p.natDegree ≤ a+Q*b := by
  by_cases h : p = 0
  · simp [h]
  obtain ⟨i,hi,j,hj,H⟩ := hp _ (mem_support_iff.mp (natDegree_mem_support_of_ne_zero h))
  rw [H]
  exact Nat.add_le_add hi.le (Nat.mul_le_mul_left _ hj.le)

theorem horizontal (Q : ℕ) (hp : p.natDegree ≤ a) : Box Q (a+1) 1 p := by
  intro k hk
  exact ⟨k,Nat.lt_succ_of_le ((le_natDegree_of_ne_zero hk).trans hp),0,by decide,by simp⟩

variable [Fintype F]

theorem vertical (hp : p.natDegree ≤ a) (hQ : Q = Fintype.card F) :
    Box Q 1 (a+1) (p ^ Q) := by
  have h₀ : 0 < Q := hQ.symm ▸ Fintype.card_pos
  have H : expand F Q p = p ^ Q := by
    rw [hQ]
    exact FiniteField.Polynomial.expand_card p
  rw [← H]
  intro k hk
  rw [coeff_expand h₀] at hk
  split at hk
  · rename_i hd
    exact ⟨0,by decide,k/Q,Nat.lt_succ_of_le ((le_natDegree_of_ne_zero hk).trans hp),
      by rw [Nat.zero_add, Nat.mul_div_cancel' hd]⟩
  · contradiction

theorem square_box {q : F[X]} (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b)
    (hQ : Q = Fintype.card F) : Box Q (a+1) (b+1) (p*q^Q) :=
  ((horizontal Q hp).mul (vertical hq hQ)).mono (by omega) (by omega)

theorem gap_box (hQ : Q = Fintype.card F) :
    Box Q 2 2 (X^Q - X : F[X]) := by
  have h : natDegree (X : F[X]) ≤ 1 := by simp
  exact ((vertical h hQ).mono (by decide) (by decide)).sub
    ((horizontal Q h).mono (by decide) (by decide))

end PolylogExtractors.Dense.Weil

end

/-! ## Rectangles remain sparse after translation to the pole -/

section

namespace PolylogExtractors.Dense.Weil
open Polynomial Finset

variable {F : Type*} [Field F] {Q a b : ℕ} {p : F[X]}

theorem order_pow {x : F} (hp : p ≠ 0) (m : ℕ) :
    rootMultiplicity x (p^m) = m * rootMultiplicity x p := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp) hp), ih, Nat.succ_mul]

variable [Fintype F]

theorem Box.translate (h : Box Q a b p) (hQ : Q = Fintype.card F) (x : F) :
    Box Q a b (p.comp (X+C x)) := by
  rw [comp_eq_sum_left, Polynomial.sum]
  refine Box.sum fun k hk => ?_
  obtain ⟨i,hi,j,hj,rfl⟩ := h _ (mem_support_iff.mp hk)
  rw [pow_add, Nat.mul_comm Q j, pow_mul, ← mul_assoc]
  have hd (r : ℕ) : natDegree ((X+C x)^r) ≤ r :=
    natDegree_pow_le.trans (by rw [natDegree_X_add_C, mul_one])
  exact (square_box ((natDegree_C_mul_le _ _).trans (hd i)) (hd j) hQ).mono hi hj

theorem Box.order (h : Box Q a b p) (hp : p ≠ 0) (hQ : Q = Fintype.card F) (x : F) :
    ∃ i < a, ∃ j < b, rootMultiplicity x p = i + Q*j := by
  rw [rootMultiplicity_eq_natTrailingDegree]
  exact h.translate hQ x _ (coeff_natTrailingDegree_ne_zero.mpr
    (comp_X_add_C_ne_zero_iff.mpr hp))

end PolylogExtractors.Dense.Weil

end

/-! ## The two separated residue classes cannot cancel at a simple pole -/

section

namespace PolylogExtractors.Dense.Weil
open Polynomial Finset

variable {F : Type*} [Field F] [Fintype F] {Q A B H : ℕ} {u v W V : F[X]} {x : F}

private theorem separate {i j k l : ℕ} (hi : i < A) (hk : k < A)
    (hA : A ≤ H) (hH : 2*H = Q) :
    H + (i + Q*j) ≠ k + Q*l := by
  intro he
  rw [← Nat.add_assoc] at he
  have e := congrArg (· % Q) he
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at e
  omega

theorem survive (hQ : Q = Fintype.card F) (hA : A ≤ H) (hH : 2*H = Q)
    (hW : rootMultiplicity x W = 1) (hV : eval x V ≠ 0)
    (hu : Box Q A B u) (hv : Box Q A B v) (h : u ≠ 0 ∨ v ≠ 0) :
    W^H*u + V*v ≠ 0 := by
  intro hz
  have hw : W ≠ 0 := (rootMultiplicity_pos'.mp (hW.symm ▸ Nat.zero_lt_one)).1
  have hn : V ≠ 0 := fun e => hV (by rw [e, eval_zero])
  have h₁ : W^H*u = -(V*v) := eq_neg_of_add_eq_zero_left hz
  have h₂ : u ≠ 0 := by
    intro e
    rw [e, mul_zero, zero_add] at hz
    exact (mul_ne_zero hn (h.resolve_left (not_not.mpr e))) hz
  have h₃ : v ≠ 0 := by
    intro e
    rw [e, mul_zero, add_zero] at hz
    exact mul_ne_zero (pow_ne_zero H hw) h₂ hz
  have hr := congrArg (rootMultiplicity x) h₁
  have he : rootMultiplicity x (-(V*v)) = rootMultiplicity x (V*v) := by
    simpa using rootMultiplicity_C_mul (p := V*v) (x := x) (neg_ne_zero.mpr
      (one_ne_zero : (1:F) ≠ 0))
  rw [he, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero H hw) h₂),
    rootMultiplicity_mul (mul_ne_zero hn h₃), order_pow hw, hW, Nat.mul_one,
    rootMultiplicity_eq_zero (show ¬ V.IsRoot x from hV), Nat.zero_add] at hr
  obtain ⟨i,hi,j,_,e⟩ := hu.order h₂ hQ x
  obtain ⟨k,hk,l,_,e'⟩ := hv.order h₃ hQ x
  rw [e,e'] at hr
  exact separate hi hk hA hH hr

end PolylogExtractors.Dense.Weil

end

/-! ## Free coefficients of an exponent rectangle -/

section

namespace PolylogExtractors.Dense.Weil
open Polynomial Finset

variable {F : Type*} [Field F] {Q a b : ℕ} {p q : F[X]}

/-- Grid of coefficients indexed by a × b exponent pairs. -/
abbrev Array (F : Type*) (a b : ℕ) := Fin a × Fin b → F

/-- Polynomial exponent i + Qj assigned to the index pair (i,j). -/
@[expose] def place (Q : ℕ) (ij : Fin a × Fin b) : ℕ := ij.1.val + Q*ij.2.val

theorem place_inj (ha : a ≤ Q) :
    Function.Injective (place (a := a) (b := b) Q) := by
  rintro ⟨i,j⟩ ⟨r,s⟩ h
  change i.val + Q*j.val = r.val + Q*s.val at h
  have hu := congrArg (· % Q) h
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (i.isLt.trans_le ha),
    Nat.mod_eq_of_lt (r.isLt.trans_le ha)] at hu
  have e : i = r := Fin.ext hu
  subst r
  exact Prod.ext rfl (Fin.ext (Nat.eq_of_mul_eq_mul_left (by omega : 0 < Q)
    (Nat.add_left_cancel h)))

/-- Form a polynomial from the array using exponents i + Qj. -/
@[expose] def writeBox (Q : ℕ) (u : Array F a b) : F[X] :=
  ∑ ij, monomial (place Q ij) (u ij)

/-- Read the coefficients at exponents i + Qj back into a rectangle. -/
@[expose] def readBox (Q a b : ℕ) (p : F[X]) : Array F a b :=
  fun ij => p.coeff (place Q ij)

theorem box_write (u : Array F a b) : Box Q a b (writeBox Q u) := by
  apply Box.sum
  intro ij _ k hk
  have h : k = place Q ij := by
    by_contra ne
    exact hk (by simp [coeff_monomial, Ne.symm ne])
  exact ⟨ij.1.val,ij.1.isLt,ij.2.val,ij.2.isLt,h⟩

theorem read_write (ha : a ≤ Q) (u : Array F a b) :
    readBox Q a b (writeBox Q u) = u := by
  funext ij
  rw [readBox, writeBox, finsetSum_coeff, sum_eq_single_of_mem ij (mem_univ _)]
  · simp
  intro k _ hne
  have h : place Q k ≠ place Q ij := (place_inj ha).ne hne
  simp [coeff_monomial,h]

theorem write_inj (ha : a ≤ Q) : Function.Injective (writeBox (F := F) (a := a) (b := b) Q) :=
  Function.LeftInverse.injective (read_write ha)

theorem box_ext (hp : Box Q a b p) (hq : Box Q a b q)
    (h : readBox Q a b p = readBox Q a b q) : p = q := by
  ext k
  by_cases he : ∃ i < a, ∃ j < b, k = i+Q*j
  · obtain ⟨i,hi,j,hj,rfl⟩ := he
    exact congrFun h (⟨i,hi⟩,⟨j,hj⟩)
  have h1 := not_ne_iff.mp (mt (hp k) he)
  have h2 := not_ne_iff.mp (mt (hq k) he)
  exact h1.trans h2.symm

end PolylogExtractors.Dense.Weil

end

/-! ## Existence of two auxiliary polynomials by counting coefficients -/

section

namespace PolylogExtractors.Dense.Weil
open Polynomial Finset

variable {F : Type*} [Field F] [Fintype F] {Q A B a b c d : ℕ}

private abbrev Data (F : Type*) (A B c d : ℕ) :=
  Array F A B × Array F A B × Array F c d

private theorem count (F : Type*) [Field F] [Fintype F] (h : a*b < 2*A*B + c*d) :
    Fintype.card (Array F a b) < Fintype.card (Data F A B c d) := by
  simp only [Data, Array, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add]
  exact Nat.pow_lt_pow_right Fintype.one_lt_card (by rw [Nat.mul_assoc, two_mul] at h; omega)

theorem auxiliary (h : a*b < 2*A*B + c*d) (hA : A ≤ Q) (hc : c ≤ Q)
    (R S T : F[X]) (hT : T ≠ 0)
    (hR : ∀ u, Box Q A B u → Box Q a b (R*u))
    (hS : ∀ u, Box Q A B u → Box Q a b (S*u))
    (ht : ∀ v, Box Q c d v → Box Q a b (T*v)) :
    ∃ u v : F[X], Box Q A B u ∧ Box Q A B v ∧ (u ≠ 0 ∨ v ≠ 0) ∧ T ∣ R*u+S*v := by
  let L (x : Data F A B c d) :=
    R * writeBox Q x.1 + S * writeBox Q x.2.1 - T * writeBox Q x.2.2
  have box (x) : Box Q a b (L x) :=
    ((hR _ (box_write _)).add (hS _ (box_write _))).sub (ht _ (box_write _))
  obtain ⟨x,y,hne,hxy⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun x => readBox Q a b (L x)) (count F h)
  have he := box_ext (box x) (box y) hxy
  unfold L at he
  refine ⟨writeBox Q x.1 - writeBox Q y.1, writeBox Q x.2.1 - writeBox Q y.2.1,
    (box_write _).sub (box_write _), (box_write _).sub (box_write _), ?_,
    writeBox Q x.2.2 - writeBox Q y.2.2, ?_⟩
  · by_contra! hu
    have h₀ := sub_eq_zero.mp hu.1
    have h₁ := sub_eq_zero.mp hu.2
    rw [h₀, h₁] at he
    have h₂ := mul_left_cancel₀ hT (sub_right_injective he)
    exact hne (Prod.ext (write_inj hA h₀) (Prod.ext (write_inj hA h₁) (write_inj hc h₂)))
  · rw [mul_sub, mul_sub, mul_sub, ← add_sub_add_comm]
    rw [sub_eq_sub_iff_add_eq_add] at he ⊢
    rwa [add_comm (T * _)]

end PolylogExtractors.Dense.Weil

end

/-! ## Counting simultaneous coefficient constraints -/

section

namespace PolylogExtractors.Dense.Weil
open Nat

/-- The normalization m² ≤ Q ≤ 2m² includes odd extension degrees. -/
structure Sizes (Q m j A B : ℕ) : Prop where
  low : m*m ≤ Q
  high : Q ≤ 2*(m*m)
  large : 8 ≤ m
  thin : 4*j ≤ m
  pos : 1 ≤ j
  first : 4*A = Q
  second : 2*B = m + 40*j

variable {Q m j A B : ℕ}

private theorem rectangle (a b : ℕ) (ha : m ≤ a) (hb : m ≤ b) :
    (a-m)*(b-m) + m*(a+b) = a*b + m*m := by
  have hu := Nat.sub_add_cancel ha
  have hv := Nat.sub_add_cancel hb
  generalize a-m = x at *
  generalize b-m = y at *
  rw [← hu, ← hv]
  ring

namespace Sizes

variable (h : Sizes Q m j A B)
include h

theorem cap : A + m*j ≤ Q := by
  have h' := Nat.mul_le_mul_left m h.thin
  nlinarith [h.low, h.first]

theorem surplus : (A+m*j)*(B+m*j) <
    2*A*B + (A+m*j-m)*(B+m*j-m) := by
  have hm : m ≤ m*j := Nat.le_mul_of_pos_right _ h.pos
  have hr := rectangle (m := m) (A+m*j) (B+m*j) (by omega) (by omega)
  have hd := Nat.mul_le_mul_right j h.low
  have hx := Nat.mul_le_mul_right (m*j) h.large
  have ha := congrArg (· * j) h.first
  have hb := congrArg (· * A) h.second
  have he := congrArg (· * m) h.second
  nlinarith only [hr, hd, hx, ha, hb, he, h.large]

theorem degree : 2*(A + Q*B + (Q/2)*j) ≤ m*(Q+84*m*j) := by
  have hx := congrArg (Q * ·) h.second
  have hy := Nat.mul_le_mul_right j h.high
  have hz := Nat.mul_le_mul_right j (show 2*(Q/2) ≤ Q by omega)
  have hc := Nat.mul_le_mul_left Q h.pos
  nlinarith only [hx, hy, hz, hc, h.first]

end Sizes

end PolylogExtractors.Dense.Weil

end

/-! ## A denominator-cleared trace, truncated at a given order -/

section

namespace PolylogExtractors.Dense.Weil
open Finset

variable {R : Type*} [CommRing R]

/-- Trace summand cleared by W^k, omitted when 2^i exceeds k. -/
@[expose] def term (k i : ℕ) (P W : R) :=
  if 2^i ≤ k then P^(2^i) * W^(k-2^i) else 0

/-- Sum the first ν trace terms with denominators cleared and powers truncated at k. -/
@[expose] def blend (ν k : ℕ) (P W : R) := ∑ i ∈ range ν, term k i P W

theorem blend_truncate {ν m H : ℕ} (P W Z : R) (hm : m ≤ H) (hZ : Z ∣ P) :
    Z^m ∣ blend ν H P W - W^(H-m)*blend ν m P W := by
  rw [blend, blend, mul_sum, ← sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  by_cases hi : 2^i ≤ m
  · rw [term, ite_eq_left (hi.trans hm), term, ite_eq_left hi, mul_left_comm,
      ← pow_add, show H-m+(m-2^i) = H-2^i by omega, sub_self]
    exact dvd_zero _
  rw [term, term, ite_eq_right hi, mul_zero, sub_zero]
  split
  · exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (le_of_not_ge hi)).trans (pow_dvd_pow_of_dvd hZ _)) _
  · exact dvd_zero _

variable [CharP R 2]

theorem blend_frob (ν k t : ℕ) (P W : R) :
    blend ν k P W ^ (2^t) = blend ν k (P^(2^t)) (W^(2^t)) := by
  rw [blend, blend, sum_pow_char_pow]
  apply sum_congr rfl
  intro i _
  unfold term
  split
  · rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      Nat.mul_comm (2^i), Nat.mul_comm (k-2^i)]
  · rw [zero_pow (by positivity : (2:ℕ)^t ≠ 0)]

theorem blend_diff (ν k : ℕ) (P W p w : R) :
    blend ν k P W * w^k - blend ν k p w * W^k =
      blend ν k (P*w - p*W) (W*w) := by
  rw [blend, blend, blend, sum_mul, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold term
  split
  · rename_i h
    rw [sub_pow_char_pow, mul_pow, mul_pow, mul_pow, sub_mul]
    have e (x : R) : x^k = x^(2^i) * x^(k-2^i) := by rw [← pow_add, Nat.add_sub_of_le h]
    rw [e w, e W]
    ring
  · rw [zero_mul, zero_mul, sub_zero]

end PolylogExtractors.Dense.Weil

end

/-! # Divisibility conditions for the two auxiliary polynomials -/

section

namespace PolylogExtractors.Dense.Weil
open Polynomial Finset

variable {F : Type*} [Field F] {Q m j A B : ℕ} {P W : F[X]}

theorem Box.blend_box (hp : Box Q (j+1) (j+1) P) (hw : Box Q (j+1) (j+1) W) (ν m : ℕ) :
    Box Q (m*j+1) (m*j+1) (blend ν m P W) := by
  refine Box.sum fun i _ => ?_
  unfold term
  split
  · rename_i hi
    have e := congrArg (· * j) (Nat.add_sub_of_le hi)
    rw [Nat.add_mul] at e
    exact ((hp.pow _).mul (hw.pow _)).mono (by omega) (by omega)
  · exact Box.zero

variable [Fintype F]

theorem gap_ne (hQ : Q = Fintype.card F) : (X^Q-X : F[X]) ≠ 0 := by
  intro h
  have hx : 1 < Q := hQ.symm ▸ Fintype.one_lt_card
  have e := congrArg natDegree (sub_eq_zero.mp h)
  rw [natDegree_X_pow, natDegree_X] at e
  omega

theorem conditions (hQ : Q = Fintype.card F) (h : Sizes Q m j A B)
    {D E : F[X]} (hd : Box Q (j+1) (j+1) D) (he : Box Q (j+1) (j+1) E) (ν : ℕ) :
    ∃ u v : F[X], Box Q A B u ∧ Box Q A B v ∧ (u ≠ 0 ∨ v ≠ 0) ∧
      (X^Q-X)^m ∣ D^m*u + blend ν m E D*v := by
  have hA := h.cap
  refine auxiliary h.surplus (by omega) (by omega) _ _ _ (pow_ne_zero m (gap_ne hQ)) ?_ ?_ ?_
  · intro u hu
    rw [mul_comm _ u]
    exact hu.mul (hd.pow m)
  · intro v hv
    rw [mul_comm _ v]
    exact hv.mul (he.blend_box hd ν m)
  · intro w hw
    rw [mul_comm _ w]
    have hm : m ≤ m*j := Nat.le_mul_of_pos_right _ h.pos
    have t := (gap_box (F := F) hQ).pow (a := 1) (b := 1) m
    rw [Nat.mul_one] at t
    exact (hw.mul t).mono (by omega) (by omega)

end PolylogExtractors.Dense.Weil

end

/-! ## The trace numerator where the denominator is nonzero -/

section

namespace PolylogExtractors.Dense.Weil
open Polynomial Finset

variable {F : Type*} [Field F] {Q H ν j : ℕ}

/-- For `2*H = 2^ν`, roots where `W` is nonzero specify the requested trace value. -/
@[expose] def value (ν H : ℕ) (P W : F[X]) (c : F) :=
  blend ν H P W - C c * W^H

theorem trace_index (h : 2*H = 2^ν) {i : ℕ} (hi : i < ν) : 2^i ≤ H := by
  have := Nat.pow_le_pow_right (by decide : 0 < 2) hi
  rw [pow_succ'] at this
  omega

theorem trace_eval (h : 2*H = 2^ν) (P W : F[X]) (c z : F) (hz : eval z W ≠ 0) :
    eval z (value ν H P W c) = (tr ν (eval z P / eval z W) - c) * (eval z W)^H := by
  rw [value, eval_sub, eval_mul, eval_C, eval_pow, sub_mul]
  congr 1
  rw [blend, tr, eval_finsetSum, sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hp := trace_index h (mem_range.mp hi)
  rw [term, ite_eq_left hp, eval_mul, eval_pow, eval_pow, div_pow,
    show (eval z W)^H = (eval z W)^(2^i) * (eval z W)^(H-2^i) by
      rw [← pow_add, Nat.add_sub_of_le hp], ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hz)]

theorem trace_pole (h : 2*H = 2^ν) (P W : F[X]) (c z : F)
    (hz : eval z W = 0) (hp : eval z P ≠ 0) : eval z (value ν H P W c) ≠ 0 := by
  have hν : 1 ≤ ν := by by_contra! ht; rw [show ν = 0 by omega] at h; omega
  have he : 2^(ν-1) = H := by
    have e := congrArg (fun k => (2:ℕ)^k) (Nat.sub_add_cancel hν)
    rw [pow_succ'] at e
    omega
  have hh : 0 < H := he ▸ (by positivity : 0 < (2:ℕ)^(ν-1))
  rw [value, eval_sub, eval_mul, eval_pow, hz, zero_pow hh.ne', mul_zero, sub_zero,
    blend, eval_finsetSum, sum_eq_single_of_mem (ν-1) (mem_range.mpr (by omega))]
  · rw [term, he, ite_eq_left le_rfl, Nat.sub_self, pow_zero, mul_one, eval_pow]
    exact pow_ne_zero _ hp
  intro i hi hn
  have hi' := mem_range.mp hi
  have ht : 2^i < H := by
    rw [← he]
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  rw [term, ite_eq_left ht.le, eval_mul, eval_pow, eval_pow, hz,
    zero_pow (by omega : H - 2^i ≠ 0), mul_zero]

end PolylogExtractors.Dense.Weil

end

/-! ## Degrees and the Frobenius difference of the numerator -/

section

namespace PolylogExtractors.Dense.Weil
open Polynomial Finset

variable {F : Type*} [Field F] {Q H ν j : ℕ} {P W : F[X]}

theorem trace_degree (hP : P.natDegree ≤ j) (hW : W.natDegree ≤ j) (c : F) :
    (value ν H P W c).natDegree ≤ H*j := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    unfold term
    split
    · rename_i hi
      refine natDegree_mul_le.trans ((Nat.add_le_add (natDegree_pow_le_of_le _ hP)
        (natDegree_pow_le_of_le _ hW)).trans ?_)
      rw [← Nat.add_mul, Nat.add_sub_of_le hi]
    · simp
  · exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le_of_le _ hW)

theorem combined_degree {u v : F[X]} {A B : ℕ}
    (hP : P.natDegree ≤ j) (hW : W.natDegree ≤ j) (c : F)
    (hu : Box Q A B u) (hv : Box Q A B v) :
    (W^H*u + value ν H P W c * v).natDegree ≤ A + Q*B + H*j := by
  apply (natDegree_add_le _ _).trans
  rw [Nat.add_comm (A+Q*B)]
  exact max_le (natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow_le_of_le _ hW) hu.degree))
    (natDegree_mul_le.trans (Nat.add_le_add (trace_degree hP hW c) hv.degree))

variable [Fintype F] [CharP F 2]

theorem trace_diff (hQ : Q = Fintype.card F) (hq : Q = 2^ν)
    (P W : F[X]) (c : F) (H : ℕ) :
    value ν H P W c * (W^Q)^H - value ν H P W c ^ Q * W^H =
      blend ν H (P*W^Q - P^Q*W) (W*W^Q) := by
  have hc : (C c : F[X]) ^ Q = C c := by
    rw [← C_pow, hQ, FiniteField.pow_card]
  have hs : value ν H P W c ^ Q = blend ν H (P^Q) (W^Q) - C c * (W^Q)^H := by
    rw [value, hq, sub_pow_char_pow, blend_frob, mul_pow, ← hq, hc, ← pow_mul, ← pow_mul,
      Nat.mul_comm H]
  rw [hs, value, ← blend_diff]
  ring

end PolylogExtractors.Dense.Weil

end

/-! ## Repeated vanishing at each point with prescribed trace -/

section

namespace PolylogExtractors.Dense.Weil
open Polynomial Finset

variable {F : Type*} [Field F] [Fintype F] [CharP F 2] {Q ν H m : ℕ}
  {P W u v : F[X]}

theorem multiple (hQ : Q = Fintype.card F) (hq : Q = 2^ν)
    (hm : m ≤ H) (hH : H ≤ Q) {c z : F}
    (hv : (X-C z) ∣ value ν H P W c)
    (hu : (X^Q-X)^m ∣ (W*W^Q)^m*u + blend ν m (P*W^Q-P^Q*W) (W*W^Q)*v) :
    (X-C z)^m ∣ (W^Q)^H * (W^H*u + value ν H P W c*v) := by
  let Z := X - C z
  let D := W*W^Q
  let E := P*W^Q-P^Q*W
  let V := value ν H P W c
  have eg : Z ∣ X^Q-X := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_X, eval_pow, eval_X, hQ,
      FiniteField.pow_card, sub_self]
  have ez : Z ∣ E := by
    rw [dvd_iff_isRoot, IsRoot.def]
    simp only [E, eval_sub, eval_mul, eval_pow, hQ, FiniteField.pow_card, sub_self]
  have h₁ : Z^m ∣ D^m*u + blend ν m E D*v := (pow_dvd_pow_of_dvd eg _).trans hu
  have h₂ := blend_truncate (ν := ν) E D Z hm ez
  have h₃ : Z^m ∣ V^Q :=
    (pow_dvd_pow _ (hm.trans hH)).trans (pow_dvd_pow_of_dvd hv _)
  have he : D^(H-m) * D^m = W^H * (W^Q)^H := by
    rw [← pow_add, Nat.sub_add_cancel hm, show D = W*W^Q from rfl, mul_pow]
  have hd : V*(W^Q)^H - V^Q*W^H = blend ν H E D := trace_diff hQ hq P W c H
  have goal := (dvd_add (dvd_add (dvd_mul_of_dvd_right h₁ (D^(H-m))) (dvd_mul_of_dvd_left h₂ v))
      (dvd_mul_of_dvd_left h₃ (W^H*v)))
  convert goal using 1
  rw [← hd, mul_add (D^(H-m)), ← mul_assoc (D^(H-m)), he]
  unfold V
  ring

theorem multiplicity (hQ : Q = Fintype.card F) (hq : Q = 2^ν) (h : 2*H = Q)
    (hm : m ≤ H) {c z : F} (hz : eval z W ≠ 0)
    (ht : tr ν (eval z P / eval z W) = c)
    (hu : (X^Q-X)^m ∣ (W*W^Q)^m*u + blend ν m (P*W^Q-P^Q*W) (W*W^Q)*v)
    (hn : W^H*u + value ν H P W c*v ≠ 0) :
    m ≤ rootMultiplicity z (W^H*u + value ν H P W c*v) := by
  have hw : eval z ((W^Q)^H) ≠ 0 := by
    rw [eval_pow, eval_pow]; exact pow_ne_zero _ (pow_ne_zero _ hz)
  have hw' : (W^Q)^H ≠ 0 := by intro e; apply hw; rw [e, eval_zero]
  have hv : (X-C z) ∣ value ν H P W c := by
    rw [dvd_iff_isRoot, IsRoot.def, trace_eval (h.trans hq) _ _ _ _ hz, ht, sub_self, zero_mul]
  have Ht := (le_rootMultiplicity_iff (mul_ne_zero hw' hn)).mpr
    (multiple hQ hq hm (by omega) hv hu)
  rw [rootMultiplicity_mul (mul_ne_zero hw' hn),
    rootMultiplicity_eq_zero (show ¬ ((W^Q)^H).IsRoot z from hw), Nat.zero_add] at Ht
  exact Ht

end PolylogExtractors.Dense.Weil

end

/-! ## Counting a complete trace fiber without an auxiliary extension -/

section

namespace PolylogExtractors.Dense.Weil
open Polynomial Finset

open Classical

variable {F : Type*} [Field F] [Fintype F] {Q ν m j A B H : ℕ} {P W : F[X]}

theorem count_orders (p : F[X]) (S : Finset F)
    (h : ∀ z ∈ S, m ≤ rootMultiplicity z p) : m*S.card ≤ p.natDegree := by
  calc
    _ = ∑ _z ∈ S, m := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
    _ ≤ ∑ z ∈ S, rootMultiplicity z p := sum_le_sum h
    _ ≤ ∑ z, rootMultiplicity z p := sum_le_sum_of_subset (subset_univ S)
    _ = p.roots.card := by
      simp only [← count_roots, Multiset.sum_count_eq_card (fun _ _ => mem_univ _)]
    _ ≤ p.natDegree := card_roots' p

/-- Both signs of the trace use this same multiplicity argument. -/
theorem stepanov [CharP F 2]
    (hQ : Q = Fintype.card F) (hq : Q = 2^ν) (hH : 2*H = Q)
    (h : Sizes Q m j A B)
    (hP : P.natDegree ≤ j) (hW : W.natDegree ≤ j)
    {x : F} (hx : rootMultiplicity x W = 1) (hne : eval x P ≠ 0)
    (c : F) (S : Finset F)
    (hs : ∀ z ∈ S, eval z W ≠ 0 ∧ tr ν (eval z P / eval z W) = c) :
    m*S.card ≤ A + Q*B + H*j := by
  have he : Box Q (j+1) (j+1) (P*W^Q-P^Q*W) := by
    rw [mul_comm (P^Q)]
    exact (square_box hP hW hQ).sub (square_box hW hP hQ)
  obtain ⟨u,v,hu,hv,h₁,h₂⟩ := conditions hQ h (square_box hW hW hQ) he ν
  have hA : A ≤ H := by have := h.first; omega
  have hM : m ≤ H := by
    have e := Nat.mul_le_mul_right m h.large
    have := h.low
    omega
  have hz : eval x W = 0 := (rootMultiplicity_pos'.mp (by rw [hx]; decide)).2
  have ht := trace_pole (hH.trans hq) P W c x hz hne
  have hn := survive hQ hA hH hx ht hu hv h₁
  refine (count_orders (W^H*u + value ν H P W c*v) S ?_).trans
    (combined_degree hP hW c hu hv)
  intro z hz
  exact multiplicity hQ hq hH hM (hs z hz).1 (hs z hz).2 h₂ hn

end PolylogExtractors.Dense.Weil

end

/-! ## Uniform cardinality bound for every trace fiber -/

section

namespace PolylogExtractors.Dense.Weil
open Polynomial Finset

variable {F : Type*} [Field F] [Fintype F] [CharP F 2] {ν j : ℕ} {P W : F[X]}

theorem dyadic (ν : ℕ) : root ν * root ν ≤ 2^ν ∧ 2^ν ≤ 2*(root ν*root ν) := by
  unfold root
  rw [← pow_add, ← pow_succ']
  exact ⟨Nat.pow_le_pow_right (by decide) (by omega),
    Nat.pow_le_pow_right (by decide) (by omega)⟩

theorem choose_sizes (hm : 8 ≤ root ν) (hj : 4*j ≤ root ν) (h1 : 1 ≤ j) :
    Sizes (2^ν) (root ν) j (2^ν/4) (root ν/2+20*j) := by
  have hν : 2 ≤ ν := by
    by_contra! ht
    have : ν/2 = 0 := by omega
    rw [root, this, pow_zero] at hm
    omega
  have hd : 4 ∣ 2^ν := pow_dvd_pow (2:ℕ) hν
  have he : 2 ∣ root ν := pow_dvd_pow (2:ℕ) (by omega : 1 ≤ ν/2)
  refine ⟨(dyadic ν).1, (dyadic ν).2, hm, hj, h1, Nat.mul_div_cancel' hd, ?_⟩
  rw [Nat.mul_add, Nat.mul_div_cancel' he]
  omega

theorem fiber_bound (hQ : Fintype.card F = 2^ν) (hj : 1 ≤ j)
    (hP : P.natDegree ≤ j) (hW : W.natDegree ≤ j)
    {x : F} (hx : rootMultiplicity x W = 1) (hne : eval x P ≠ 0)
    (c : F) (S : Finset F)
    (hs : ∀ z ∈ S, eval z W ≠ 0 ∧ tr ν (eval z P / eval z W) = c) :
    2*S.card ≤ 2^ν + 84*root ν*j := by
  have hcard := S.card_le_univ.trans hQ.le
  have h0 := (dyadic ν).2
  have h1 := Nat.mul_le_mul_left (root ν) hj
  by_cases hm : 8 ≤ root ν
  · by_cases h : 4*j ≤ root ν
    · have ht := choose_sizes hm h hj
      have hH : 2*(2^ν/2) = 2^ν := by have := ht.first; omega
      have hu := stepanov hQ.symm rfl hH ht hP hW hx hne c S hs
      apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < root ν)
      rw [Nat.mul_left_comm]
      exact (Nat.mul_le_mul_left _ hu).trans ht.degree
    · nlinarith
  · nlinarith

end PolylogExtractors.Dense.Weil

end

/-! ## The absolute trace as a binary linear functional -/

section

namespace PolylogExtractors.Dense.Weil
open Polynomial Finset

variable {F : Type*} [Field F] [CharP F 2] {ν : ℕ}

theorem tr_add (ν : ℕ) (x y : F) : tr ν (x+y) = tr ν x + tr ν y := by
  simp only [tr, add_pow_char_pow, sum_add_distrib]

omit [CharP F 2] in
theorem tr_zero (ν : ℕ) : tr ν (0:F) = 0 := by
  unfold tr
  exact sum_eq_zero fun i _ => zero_pow (by positivity)

variable [Fintype F]

theorem tr_binary (hQ : Fintype.card F = 2^ν) (x : F) :
    tr ν x = 0 ∨ tr ν x = 1 := by
  apply eq_zero_or_one_of_sq_eq_self
  have he (i : ℕ) : (x^(2^i))^2 = x^(2^(i+1)) := by rw [pow_succ 2 i, pow_mul]
  have hm : tr ν x ^ (2^1 : ℕ) = ∑ i ∈ range ν, x^(2^(i+1)) := by
    rw [tr, sum_pow_char_pow]
    simp only [pow_one, he]
  rw [pow_one] at hm
  rw [hm]
  apply add_right_cancel (b := x)
  have h := sum_range_succ' (fun i => x^(2^i)) ν
  rw [sum_range_succ, pow_zero, pow_one, ← hQ, FiniteField.pow_card] at h
  exact h.symm

omit [CharP F 2] in
theorem tr_nonzero (hQ : Fintype.card F = 2^ν) :
    ∃ x : F, tr ν x ≠ 0 := by
  have hν : 0 < ν := by
    have h := Fintype.one_lt_card (α := F)
    rw [hQ] at h
    exact Nat.pos_of_ne_zero fun he => by rw [he, pow_zero] at h; omega
  let f : F[X] := ∑ i ∈ range ν, X^(2^i)
  have hf : f ≠ 0 := by
    suffices f.coeff 1 ≠ 0 from fun h => this (by rw [h, coeff_zero])
    unfold f
    rw [finsetSum_coeff, sum_eq_single_of_mem 0 (mem_range.mpr hν)]
    · simp
    intro i _ hi
    have hi' : 1 < (2:ℕ)^i := one_lt_pow₀ (by decide) hi
    simp [coeff_X_pow, hi'.ne]
  have hd : f.natDegree ≤ 2^(ν-1) := by
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
    rw [natDegree_X_pow]
    exact Nat.pow_le_pow_right (by decide) (by have := mem_range.mp hi; omega)
  by_contra! hn
  have he : (univ : Finset F).card ≤ f.natDegree := by
    refine card_le_degree_of_subset_roots ?_
    intro z _
    rw [mem_roots hf, IsRoot.def]
    simp only [f, eval_finsetSum, eval_pow, eval_X]
    exact hn z
  rw [card_univ, hQ] at he
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : ν-1 < ν)).not_ge (he.trans hd)

end PolylogExtractors.Dense.Weil

end

/-! # A complete binary character sum with one simple pole -/

section

namespace PolylogExtractors.Dense.Weil
open Polynomial Finset

open Classical

variable {F : Type} [Field F] [Fintype F] [CharP F 2] {ν j : ℕ}
  {P W : F[X]} {x : F}

private theorem side (hQ : Fintype.card F = 2^ν) (hj : 1 ≤ j)
    (hP : P.natDegree ≤ j) (hW : W.natDegree ≤ j)
    (hx : rootMultiplicity x W = 1) (hne : eval x P ≠ 0)
    (c : F) (u : F → ℝ) (hu : Weight u)
    (hs : ∀ z, eval z W ≠ 0 → tr ν (eval z P / eval z W) ≠ c → u z ≤ -1) :
    ∑ z, u z ≤ 86*(root ν:ℝ)*j := by
  let S (z : F) := eval z W ≠ 0 ∧ tr ν (eval z P / eval z W) = c
  let E (z : F) := eval z W = 0
  have hw : W ≠ 0 := (rootMultiplicity_pos'.mp (by rw [hx]; decide)).1
  have he : (univ.filter E).card ≤ j := by
    refine le_trans (card_le_degree_of_subset_roots (p := W) ?_) hW
    intro z hz
    exact (mem_roots hw).mpr (mem_filter.mp hz).2
  have ht := fiber_bound hQ hj hP hW hx hne c (univ.filter S) (fun _ hz => (mem_filter.mp hz).2)
  have h (z : F) : u z ≤ 2 * ((if S z then 1 else 0) + (if E z then 1 else 0)) - 1 := by
    have hz := (le_abs_self _).trans (hu z)
    by_cases e : E z
    · rw [ite_eq_left e]; split <;> linarith
    rw [ite_eq_right e]
    split
    · linarith
    · rename_i a
      have hd := hs z e (fun H => a ⟨e,H⟩)
      linarith
  refine (sum_le_sum fun z _ => h z).trans ?_
  rw [sum_sub_distrib, ← mul_sum, sum_add_distrib, sum_boole, sum_boole, sum_const,
    card_univ, hQ, nsmul_eq_mul, mul_one, sub_le_iff_le_add]
  have hb : j ≤ root ν*j := Nat.le_mul_of_pos_left _ (by unfold root; positivity)
  rw [Nat.mul_assoc 84] at ht
  exact_mod_cast (by rw [Nat.mul_assoc 86]; omega :
    2*((univ.filter S).card+(univ.filter E).card) ≤ 86*root ν*j + 2^ν)

/-- At each zero of `W`, the test may take any real value of magnitude at most one. -/
theorem character_sum (hQ : Fintype.card F = 2^ν) (hj : 1 ≤ j)
    (hP : P.natDegree ≤ j) (hW : W.natDegree ≤ j)
    (hx : rootMultiplicity x W = 1) (hne : eval x P ≠ 0)
    (u : F → ℝ) (hu : Weight u)
    (hs : ∀ z, eval z W ≠ 0 → u z = sign (tr ν (eval z P / eval z W) = 0)) :
    |∑ z, u z| ≤ 86*(root ν:ℝ)*j := by
  refine abs_le.mpr ⟨?_, side hQ hj hP hW hx hne 0 u hu ?_⟩
  · have h := side hQ hj hP hW hx hne 1 (fun z => -u z)
      (fun z => by rw [abs_neg]; exact hu z) (fun z hz ht => by
        rw [hs z hz, sign, ite_eq_left ((tr_binary hQ _).resolve_right ht)])
    rwa [sum_neg_distrib, neg_le] at h
  · intro z hz ht
    rw [hs z hz, sign, ite_eq_right ht]

end PolylogExtractors.Dense.Weil

end

/-! ## Rational tests with an explicit denominator -/

section

namespace PolylogExtractors.Dense.RatTest
open Polynomial Finset Classical

namespace Term

variable {F I : Type} [Field F] {x : F} {a : Term F} {d : ℕ}

/-- The denominator has a simple root at x and the numerator is nonzero there. -/
@[expose] def Simple (a : Term F) (x : F) :=
  rootMultiplicity x a.den = 1 ∧ eval x a.num ≠ 0
theorem Simple.zero (h : a.Simple x) : eval x a.den = 0 :=
  (rootMultiplicity_pos'.mp (by rw [h.1]; decide)).2

/-- Add rational terms over the product of their denominators. -/
@[expose] def bulk [Fintype I] [DecidableEq I] (f : I → Term F) : Term F where
  num := ∑ i, (f i).num * (∏ j ∈ univ.erase i, (f j).den)
  den := ∏ i, (f i).den
  nz := prod_ne_zero_iff.mpr fun i _ => (f i).nz

private theorem den_deg {f : I → Term F} (hd : ∀ i, (f i).Deg d) (S : Finset I) :
    (∏ i ∈ S, (f i).den).natDegree ≤ S.card*d := by
  refine (natDegree_prod_le _ _).trans ?_
  exact (sum_le_sum fun i (_ : i ∈ S) => (hd i).2).trans (by simp)

variable [Fintype I] [DecidableEq I] {f : I → Term F}

theorem bulk_deg (hd : ∀ i, (f i).Deg d) : (bulk f).Deg (Fintype.card I*d) := by
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
    refine natDegree_mul_le.trans ((Nat.add_le_add (hd i).1 (den_deg hd (univ.erase i))).trans ?_)
    rw [Nat.add_comm, ← Nat.succ_mul,Nat.succ_eq_add_one,card_erase_add_one (mem_univ i),card_univ]
  · simpa only [bulk,card_univ] using den_deg hd univ

theorem regular : (bulk f).Regular x ↔ ∀ i, (f i).Regular x := by
  simp only [Regular,bulk,eval_prod,prod_ne_zero_iff,mem_univ,forall_const]

theorem value (h : (bulk f).Regular x) : (bulk f).val x = ∑ i, (f i).val x := by
  refine (div_eq_iff h).mpr ?_
  rw [sum_mul]
  change eval x (∑ i, (f i).num * (∏ j ∈ univ.erase i, (f j).den)) = _
  rw [eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul]
  change _ = (f i).val x * eval x (∏ j, (f j).den)
  rw [← mul_prod_erase _ _ (mem_univ i),eval_mul,← mul_assoc,val,div_mul_cancel₀ _ (regular.mp h i)]

end Term

end PolylogExtractors.Dense.RatTest

end

/-! ## An isolated simple pole survives summation -/

section

namespace PolylogExtractors.Dense.RatTest
open Polynomial Finset Classical

variable {F I : Type} [Field F] [Fintype I] [DecidableEq I] {x : F}
  {f : I → Term F} {i : I}

theorem Term.simple (hs : (f i).Simple x) (hr : ∀ j, j ≠ i → (f j).Regular x) :
    (bulk f).Simple x := by
  have e : eval x (∏ j ∈ univ.erase i, (f j).den) ≠ 0 := by
    rw [eval_prod]
    exact prod_ne_zero_iff.mpr fun j hj => hr j (mem_erase.mp hj).1
  constructor
  · have nz := (bulk f).nz
    change (∏ j, (f j).den) ≠ 0 at nz
    change rootMultiplicity x (∏ j, (f j).den) = 1
    rw [← mul_prod_erase _ _ (mem_univ i)] at nz ⊢
    rw [rootMultiplicity_mul nz,hs.1,rootMultiplicity_eq_zero e,Nat.add_zero]
  · simp only [bulk,eval_finsetSum,eval_mul]
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · exact mul_ne_zero hs.2 e
    intro j _ hj
    rw [eval_prod, prod_eq_zero (mem_erase.mpr ⟨hj.symm, mem_univ _⟩) hs.zero, mul_zero]

variable [Fintype F] [CharP F 2] {ν : ℕ}

/-- One if the ν-term trace vanishes and minus one otherwise. -/
@[expose] def χ (ν : ℕ) (x : F) := sign (Weil.tr ν x = 0)

theorem chi_add (hQ : Fintype.card F = 2^ν) (x y : F) : χ ν (x+y) = χ ν x * χ ν y := by
  unfold χ
  rw [Weil.tr_add]
  rcases Weil.tr_binary hQ x with h|h <;> rcases Weil.tr_binary hQ y with e|e <;>
    simp [sign,h,e,CharTwo.add_self_eq_zero]

omit [Fintype I] in
theorem chi_sum (hQ : Fintype.card F = 2^ν) (u : I → F) (s : Finset I) :
    χ ν (∑ i ∈ s, u i) = ∏ i ∈ s, χ ν (u i) := by
  induction s using Finset.induction_on with
  | empty => simp [χ,sign,Weil.tr_zero]
  | insert i s hi ih => rw [sum_insert hi,prod_insert hi,chi_add hQ,ih]

end PolylogExtractors.Dense.RatTest

end

/-! ## Trace duality for a binary prefix -/

section

namespace PolylogExtractors.Dense.RatTest
open Polynomial Finset Classical

variable {F : Type} [Field F] [Fintype F] [CharP F 2] {ν m : ℕ}

/-- Binary indicator of a nonzero ν-term trace. -/
def scalar (ν : ℕ) (x : F) : ZMod 2 := if Weil.tr ν x = 0 then 0 else 1

omit [Fintype F] [CharP F 2] in
theorem scalar_zero (ν : ℕ) (x : F) : scalar ν x = 0 ↔ Weil.tr ν x = 0 := by
  unfold scalar
  split <;> simp_all

theorem scalar_add (hQ : Fintype.card F = 2^ν) (x y : F) :
    scalar ν (x+y) = scalar ν x + scalar ν y := by
  unfold scalar
  rw [Weil.tr_add]
  rcases Weil.tr_binary hQ x with h|h <;> rcases Weil.tr_binary hQ y with e|e <;>
    simp [h,e,CharTwo.add_self_eq_zero]

variable [Algebra (ZMod 2) F]

theorem multiplier (hQ : Fintype.card F = 2^ν) (σ : F ≃ₗ[ZMod 2] Word ν)
    (h : m ≤ ν) (a : Word m) :
    ∃ c : F, (a ≠ 0 → c ≠ 0) ∧ ∀ y : F, phase a (window m 0 (σ y)) = χ ν (c*y) := by
  let τ := (AddMonoidHom.mk' (scalar (F:=F) ν) (scalar_add hQ)).toZModLinearMap 2
  have ht : τ ≠ 0 := by
    obtain ⟨x,hx⟩ := Weil.tr_nonzero hQ
    intro he
    exact hx ((scalar_zero ν x).mp (LinearMap.congr_fun he x))
  let e := Amplify.Chord.identify (fun x y : F => τ (x*y))
    (fun x y => congrArg τ (mul_comm x y))
    (fun x y z => by rw [mul_add, map_add])
    (fun _ hz => Amplify.Chord.separates ht hz)
  let L : F →ₗ[ZMod 2] Word m := (AddMonoidHom.mk'
    (fun x => window m 0 (σ x)) (by intro x y; rw [map_add, Window.add])).toZModLinearMap 2
  let c := e.symm ((Flat.linear a).comp L)
  have he : e c = (Flat.linear a).comp L := e.apply_symm_apply _
  refine ⟨c, ?_, fun y => ?_⟩
  · intro ha hc
    apply ha
    have H : Flat.linear a = 0 := by
      apply LinearMap.ext
      intro x
      obtain ⟨z,rfl⟩ := Window.onto h x
      obtain ⟨y,rfl⟩ := σ.surjective z
      change ((Flat.linear a).comp L) y = 0
      rw [← he, hc, map_zero]
      rfl
    rw [← Flat.coords_linear a, H]
    rfl
  · rw [Fourier.swap,χ,← scalar_zero]
    change sign (((Flat.linear a).comp L) y = 0) = sign (e c y = 0)
    rw [he]

end PolylogExtractors.Dense.RatTest

end

/-! ## Multiplying a rational reciprocal by a trace coefficient -/

section

namespace PolylogExtractors.Dense.RatTest
open Polynomial Finset Classical

namespace Term
variable {F : Type} [Field F] {c z : F} {a : Term F} {D : ℕ}

/-- Represent zero with denominator one. -/
@[expose] def zero (F : Type) [Field F] : Term F := ⟨0,1,one_ne_zero⟩
/-- Weighted reciprocal c/a, defined as zero when the numerator of a vanishes identically. -/
@[expose] def reciprocal (c : F) (a : Term F) : Term F :=
  if h : a.num = 0 then zero F else ⟨C c*a.den,a.num,h⟩

theorem reciprocal_deg (c : F) (ha : a.Deg D) : (reciprocal c a).Deg D := by
  rw [reciprocal]
  split
  · simp [zero,Deg]
  exact ⟨(natDegree_C_mul_le ..).trans ha.2,ha.1⟩

theorem reciprocal_regular (c : F) (h : eval z a.num ≠ 0) :
    (reciprocal c a).Regular z := by
  have hn : a.num ≠ 0 := fun e => h (by rw [e,eval_zero])
  rw [reciprocal,dite_eq_right hn]
  exact h

theorem reciprocal_zero (c : F) (h : a.num = 0) (z : F) :
    (reciprocal c a).Regular z := by
  simp [reciprocal,h,zero,Regular]

theorem reciprocal_val (c : F) (a : Term F) (z : F) :
    (reciprocal c a).val z = c*(a.val z)⁻¹ := by
  unfold reciprocal
  split
  · rename_i h
    simp [zero,val,h]
  · simp only [val,eval_mul,eval_C,inv_div,mul_div_assoc]

/-- Add a field constant while preserving the denominator. -/
@[expose] def plus (a : Term F) (c : F) : Term F :=
  ⟨a.num+C c*a.den,a.den,a.nz⟩

theorem plus_deg (ha : a.Deg D) (c : F) : (a.plus c).Deg D :=
  ⟨natDegree_add_le .. |>.trans (max_le ha.1 ((natDegree_C_mul_le ..).trans ha.2)),ha.2⟩

theorem plus_val (h : a.Regular z) (c : F) : (a.plus c).val z = a.val z + c := by
  rw [plus,val,eval_add,eval_mul,eval_C,add_div,mul_div_cancel_right₀ _ h];rfl

/-- Linear term X − c with its unique zero at c. -/
@[expose] def linear (c : F) : Term F := ⟨X-C c,1,one_ne_zero⟩

theorem linear_deg (hd : 1 ≤ D) (c : F) : (linear c).Deg D := by simp [linear,Deg,hd]

theorem linear_simple (z : F) (hc : c ≠ 0) : (reciprocal c (linear z)).Simple z := by
  rw [reciprocal,dite_eq_right (show (linear z).num ≠ 0 from X_sub_C_ne_zero z)]
  exact ⟨rootMultiplicity_X_sub_C_self,by simpa [linear] using hc⟩

theorem linear_regular (c : F) {y z : F} (hy : z ≠ y) :
    (reciprocal c (linear y)).Regular z :=
  reciprocal_regular _ (by simp [linear,hy,sub_ne_zero])

theorem linear_val [CharP F 2] (y z : F) : (linear y).val z = z + y := by
  simp [val,linear,CharTwo.sub_eq_add]

end Term

end PolylogExtractors.Dense.RatTest

end

/-! ## Bit losses in the two contributions to the moment -/

section

namespace PolylogExtractors.Dense.RatTest
open Polynomial Finset Classical

variable {n ν h k a G p t : ℕ}

/-- The reciprocal of G is a lower bound for the excess 2k/n − ν/n. -/
structure Budget (n ν h k a G : ℕ) : Prop where
  pos : 1 ≤ G
  field : ν ≤ 2*n
  gap : G*ν + n ≤ 2*G*k
  cap : h ≤ n
  room : 256*G*(scale n + a) ≤ h

namespace Budget

theorem large (b : Budget n ν h k a G) : 256*(scale n + a) ≤ h :=
  (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ b.pos)).trans b.room

theorem hpos (b : Budget n ν h k a G) : 1 ≤ h := by
  have := b.large
  unfold scale at this
  omega

theorem choose (b : Budget n ν h k a G) :
    ∃ t p : ℕ, 1 ≤ t ∧ p = t+t ∧ p ≤ 34*n ∧ h*p ≤ 34*n ∧ 16*n ≤ h*t := by
  let t := 16*n/h + 1
  have hi : h*t ≤ 17*n := by
    unfold t
    rw [Nat.mul_add,mul_one]
    have := Nat.mul_div_le (16*n) h
    have := b.cap
    omega
  have hlo : 16*n < h*t := (Nat.div_lt_iff_lt_mul b.hpos).mp
    (Nat.lt_succ_self _) |>.trans_eq (mul_comm _ _)
  refine ⟨t,t+t, Nat.succ_pos _,rfl,?_,?_,hlo.le⟩
  · have ht := Nat.le_mul_of_pos_left t b.hpos
    omega
  rw [mul_add]
  omega

theorem first (b : Budget n ν h k a G) (hp : h*p ≤ 34*n) :
    ν/2 + 10*scale n + (a*p+1) ≤ k := by
  let m := 10*scale n + (a*p+1)
  have hx : h*m ≤ n*(34*(scale n+a)) := by
    have e : 1 ≤ scale n := by unfold scale; omega
    unfold m
    nlinarith [b.cap, Nat.mul_le_mul_left a hp, Nat.mul_le_mul_right (scale n) b.cap,
      Nat.mul_le_mul_left n e]
  have hu : 2*G*m ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ b.hpos
    calc
      h*(2*G*m) = 2*G*(h*m) := by ring
      _ ≤ 2*G*(n*(34*(scale n+a))) := Nat.mul_le_mul_left _ hx
      _ = n*(68*G*(scale n+a)) := by ring
      _ ≤ n*h := Nat.mul_le_mul_left _ (le_trans (by gcongr; norm_num) b.room)
      _ = h*n := mul_comm ..
  have hg : ν+2*m ≤ 2*k := by
    apply Nat.le_of_mul_le_mul_left _ b.pos
    nlinarith [b.gap]
  unfold m at hg
  omega

theorem second (b : Budget n ν h k a G) (he : p=t+t) (ht : 16*n ≤ h*t) :
    ν + (p+1) + 10*scale n*t + (a*p+1) ≤ k + h*t := by
  have hb : 10*scale n+2*a+2 ≤ h/2 := by
    have := b.large
    unfold scale at this ⊢
    omega
  have hc : 2*(10*scale n+2*a+2)*t ≤ h*t := Nat.mul_le_mul_right _ (by omega)
  have h1 := b.hpos
  have hn := b.cap
  subst p
  nlinarith [b.field]

end Budget

end PolylogExtractors.Dense.RatTest

end
