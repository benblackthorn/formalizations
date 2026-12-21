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

abbrev Array (F : Type*) (a b : ℕ) := Fin a × Fin b → F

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

@[expose] def writeBox (Q : ℕ) (u : Array F a b) : F[X] :=
  ∑ ij, monomial (place Q ij) (u ij)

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

@[expose] def term (k i : ℕ) (P W : R) :=
  if 2^i ≤ k then P^(2^i) * W^(k-2^i) else 0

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
