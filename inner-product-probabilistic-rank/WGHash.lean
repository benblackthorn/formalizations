module

public import WalshRank

import WVote

/-! # Probabilistic rank of equality leaves -/

public section
noncomputable section
open Classical

namespace WalshRank.Gates

private theorem collision_mass {α : Type} [Fintype α] [DecidableEq α] {q : ℕ} (hq : 0 < q)
    {a b : α} (hab : a ≠ b) (w : ℝ) :
    (∑ h : α → Fin q, if h a = h b then w else 0) =
      (∑ _h : α → Fin q, w) / (q : ℝ) := by
  -- Fix all coordinates except a. Exactly one choice at a matches the value at b.
  let β := {j : α // j ≠ a} → Fin q
  let e : (α → Fin q) ≃ β × Fin q :=
    (Equiv.funSplitAt a (Fin q)).trans (Equiv.prodComm _ _)
  let b' : {j : α // j ≠ a} := ⟨b, hab.symm⟩
  let term (z : β × Fin q) : ℝ := if z.2 = z.1 b' then w else 0
  rw [Fintype.sum_equiv e (fun h => if h a = h b then w else 0) term (fun _ => rfl),
    Fintype.sum_prod_type]
  have hcard := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_fin] at hcard
  simp only [term, Fintype.sum_ite_eq', Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hcard, Nat.cast_mul]
  rw [mul_right_comm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hq.ne')]

private theorem rank_scaled_eq {n q : ℕ} (a b : Word n → Fin q) (c : ℂ) :
    (Matrix.of (fun x y => if a x = b y then c else 0) : CM n).rank ≤ q := by
  let A (j : Fin q) : CM n := Matrix.vecMulVec
    (fun x => if j = a x then c else 0) (fun y => if j = b y then 1 else 0)
  have heq : (Matrix.of (fun x y => if a x = b y then c else 0) : CM n) = ∑ j, A j := by
    ext x y
    simp only [A, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, ite_mul, zero_mul,
      Fintype.sum_ite_eq']
    split <;> simp_all
  rw [heq]
  calc
    _ ≤ ∑ j, (A j).rank := rank_sum_le _ _
    _ ≤ ∑ _j : Fin q, 1 := Finset.sum_le_sum fun _ _ => Matrix.rank_vecMulVec_le _ _
    _ = q := by simp

/-- Uniform hashing of the labels gives the leaf error and rank bounds. -/
theorem hash_leaf : HashLeaf := by
  intro n L T t f _hL ht hleaf
  obtain ⟨_, m, hmt, u, v, hf⟩ := hleaf
  have hm : m ≤ 2 ^ T := hmt.trans ht
  let q : ℕ := 2 ^ (L + T + 4)
  have hq : 0 < q := by dsimp [q]; positivity
  -- Store one independently chosen hash value for each label used on either side.
  let labels : Finset ℕ :=
    (Finset.univ.image fun z : Fin m × Word n => u z.1 z.2) ∪
      (Finset.univ.image fun z : Fin m × Word n => v z.1 z.2)
  let a (i : Fin m) (x : Word n) : labels :=
    ⟨u i x, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, x), Finset.mem_univ _, rfl⟩)⟩
  let b (i : Fin m) (y : Word n) : labels :=
    ⟨v i y, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i, y), Finset.mem_univ _, rfl⟩)⟩
  have hlabels (i : Fin m) (x y : Word n) : a i x = b i y ↔ u i x = v i y :=
    Subtype.ext_iff
  let Ω := (↥labels → Fin q)
  have : Nonempty Ω := ⟨fun _ => ⟨0, hq⟩⟩
  let w : ℝ := (Fintype.card Ω : ℝ)⁻¹
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hmass : (∑ _h : Ω, w) = 1 := by
    have hcard : 0 < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
  let C : CM n := Matrix.of fun _ _ => 1
  let A (h : Ω) (i : Fin m) : CM n :=
    Matrix.of fun x y => if h (a i x) = h (b i y) then -2 else 0
  let M (h : Ω) : CM n := C + ∑ i, A h i
  refine ⟨Ω, inferInstance, fun _ => w, M, fun _ => hw, hmass, ?_, ?_⟩
  · intro h
    have hpower : 2 ^ (L + 2 * T + 6) = (2 ^ T * q) * 4 := by
      rw [show L + 2 * T + 6 = T + (L + T + 4) + 2 by omega, pow_add, pow_add]
      rfl
    have hpos : 0 < 2 ^ T * q := Nat.mul_pos (by positivity) hq
    calc
      (M h).rank ≤ C.rank + (∑ i, A h i).rank := rank_add_le _ _
      _ ≤ 1 + ∑ i, (A h i).rank := Nat.add_le_add (rank_const_le _) (rank_sum_le _ _)
      _ ≤ 1 + ∑ _i : Fin m, q := Nat.add_le_add_left
        (Finset.sum_le_sum fun i _ => rank_scaled_eq (h ∘ a i) (h ∘ b i) (-2)) 1
      _ = 1 + m * q := by simp
      _ ≤ 1 + 2 ^ T * q := Nat.add_le_add_left (Nat.mul_le_mul_right q hm) 1
      _ ≤ 2 ^ (L + 2 * T + 6) := by rw [hpower]; omega
  · intro x y
    let bad (h : Ω) (i : Fin m) : Prop := a i x ≠ b i y ∧ h (a i x) = h (b i y)
    have hagree (h : Ω) (hg : ∀ i, ¬ bad h i) : M h x y = (f x y : ℂ) := by
      have heq (i : Fin m) : h (a i x) = h (b i y) ↔ u i x = v i y := by
        rw [← hlabels]
        refine ⟨?_, congrArg h⟩
        intro eh
        by_contra hn
        exact hg i ⟨hn, eh⟩
      rw [hf, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
        Complex.ofReal_ofNat, Complex.ofReal_sum, sub_eq_add_neg, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      simp only [M, C, A, Matrix.add_apply, Matrix.of_apply, Matrix.sum_apply, heq]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by split <;> simp_all
    have hbad (i : Fin m) : (∑ h : Ω, if bad h i then w else 0) ≤ (q : ℝ)⁻¹ := by
      by_cases e : a i x = b i y
      · have hevent (h : Ω) : ¬ bad h i := fun hb => hb.1 e
        simp only [hevent, ite_false, Finset.sum_const_zero]
        positivity
      · apply le_of_eq
        calc
          (∑ h : Ω, if bad h i then w else 0) =
              ∑ h : Ω, if h (a i x) = h (b i y) then w else 0 :=
            Finset.sum_congr rfl fun _ _ => if_congr (and_iff_right e) rfl rfl
          _ = (∑ _h : Ω, w) / (q : ℝ) := collision_mass (α := ↥labels) hq e w
          _ = (q : ℝ)⁻¹ := by rw [hmass, one_div]
    calc
      (∑ h : Ω, if M h x y = (f x y : ℂ) then 0 else w) ≤
          ∑ h : Ω, ∑ i, if bad h i then w else 0 := by
        refine Finset.sum_le_sum fun h _ => ?_
        have hnonneg (i : Fin m) : 0 ≤ (if bad h i then w else 0) := by
          split <;> simp_all
        by_cases hgood : ∀ i, ¬ bad h i
        · rw [ite_eq_left (hagree h hgood)]
          exact Finset.sum_nonneg fun i _ => hnonneg i
        · obtain ⟨i, hi⟩ := _root_.not_forall_not.mp hgood
          calc
            _ ≤ w := by split <;> simp_all
            _ ≤ ∑ j, if bad h j then w else 0 := by
              simpa only [ite_eq_left hi] using
                (Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ i))
      _ = ∑ i, ∑ h : Ω, if bad h i then w else 0 := Finset.sum_comm
      _ ≤ ∑ _i : Fin m, (q : ℝ)⁻¹ := Finset.sum_le_sum fun i _ => hbad i
      _ = (m : ℝ) / (q : ℝ) := by simp [nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ ((2 : ℝ) ^ (L + 4))⁻¹ := by
        have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
        apply (div_le_iff₀ hq').2
        have hpow : (q : ℝ) = (2 : ℝ) ^ (L + 4) * (2 : ℝ) ^ T := by
          simp only [q, Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
          congr 1
          omega
        rw [hpow, ← mul_assoc, inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ (L + 4) ≠ 0),
          one_mul]
        exact_mod_cast hm

end WalshRank.Gates
