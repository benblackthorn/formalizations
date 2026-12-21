module

public import PEDenseBlend

public section
noncomputable section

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

/-! ## The trace numerator and its values at nonpoles -/

section

namespace PolylogExtractors.Dense.Weil
open Polynomial Finset

variable {F : Type*} [Field F] {Q H ν j : ℕ}

/-- The polynomial whose nonpole roots specify the requested trace value. -/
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
