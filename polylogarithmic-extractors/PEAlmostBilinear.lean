module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Finset.SymmDiff
public import PEMateCost

public section
noncomputable section

/-! # Rank lost by deleting individual block columns -/

section

namespace PolylogExtractors.Amplify
open LinearMap Six
local notation "𝔽" => ZMod 2

variable {ι E : Type} [DecidableEq ι] [AddCommGroup E] [Module 𝔽 E]

theorem blockCut_mask (I : Finset ι) (x : ι → E) (i : ι) :
    mask E I x i = if i ∈ I then x i else 0 := rfl

theorem blockCut_nested {I J : Finset ι} (h : I ⊆ J) (x : ι → E) :
    mask E J (mask E I x) = mask E I x := by
  funext i
  rw [blockCut_mask, blockCut_mask]
  by_cases hi : i ∈ I
  · simp [hi, h hi]
  · simp [hi]

private theorem column_mono (B : (ι → E) →ₗ[𝔽] (ι → E)) {I J : Finset ι} (h : I ⊆ J) :
    range (B.comp (mask E I)) ≤ range (B.comp (mask E J)) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨mask E I x, congrArg B (blockCut_nested h x)⟩

variable [Fintype ι] [FiniteDimensional 𝔽 E]

/-- A column adds at least as much rank to a smaller set of columns. -/
private theorem column_gain (B : (ι → E) →ₗ[𝔽] (ι → E))
    {T J : Finset ι} {i : ι} (hi : i ∈ T) (hJ : J ⊆ T) (hn : i ∉ J) :
    rk (B.comp (mask E T)) + rk (B.comp (mask E J)) ≤
      rk (B.comp (mask E (insert i J))) + rk (B.comp (mask E (T.erase i))) := by
  let R := fun I => range (B.comp (mask E I))
  have hs : R T ≤ R (insert i J) ⊔ R (T.erase i) := by
    rintro _ ⟨x, rfl⟩
    refine Submodule.mem_sup.mpr ⟨_, ⟨mask E {i} x, rfl⟩, _, ⟨x, rfl⟩, ?_⟩
    rw [comp_apply, comp_apply, comp_apply, ← map_add]
    apply congrArg B
    funext j
    by_cases hj : j = i
    · subst j
      simp [blockCut_mask, hi]
    · simp [blockCut_mask, hj]
  have ht : R J ≤ R (insert i J) ⊓ R (T.erase i) := by
    refine le_inf (column_mono B (Finset.subset_insert i J)) (column_mono B ?_)
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hj), hJ hj⟩
  exact (Nat.add_le_add (Submodule.finrank_mono hs) (Submodule.finrank_mono ht)).trans_eq
    ((R (insert i J)).finrank_sup_add_finrank_inf_eq (R (T.erase i)))

/-- Charge each output block of H to the loss from deleting its column in B.
The charges together cost at most the rank of B on T. -/
theorem blockCut_accumulate {W : Type} [AddCommGroup W] [Module 𝔽 W]
    (B : (ι → E) →ₗ[𝔽] (ι → E)) (H : W →ₗ[𝔽] (ι → E)) (T : Finset ι)
    (h : ∀ i ∈ T, rk ((mask E {i}).comp H) + rk (B.comp (mask E (T.erase i))) ≤
      rk (B.comp (mask E T))) :
    rk ((mask E T).comp H) ≤ rk (B.comp (mask E T)) := by
  suffices ∀ J : Finset ι, J ⊆ T → rk ((mask E J).comp H) ≤ rk (B.comp (mask E J)) from
    this T (Finset.Subset.refl T)
  intro J
  induction J using Finset.induction_on with
  | empty =>
    intro _
    have he : mask E (∅ : Finset ι) = 0 := by
      apply LinearMap.ext
      intro x
      funext i
      simp [blockCut_mask]
    rw [he, zero_comp, rk, range_zero, finrank_bot]
    exact Nat.zero_le _
  | @insert i J hn ih =>
    intro hsub
    obtain ⟨hi, hJ⟩ := Finset.insert_subset_iff.mp hsub
    have eq : mask E (insert i J) = mask E {i} + mask E J := by
      apply LinearMap.ext
      intro x
      funext j
      by_cases hj : j = i
      · subst j
        simp [blockCut_mask, hn]
      · simp [blockCut_mask, hj]
    rw [eq, add_comp, ← eq]
    refine (rk_add _ _).trans ?_
    have a := h i hi
    have b := column_gain B hi hJ hn
    have c := ih hJ
    omega

end PolylogExtractors.Amplify

end

/-! ## The Boolean linearity test on finite sets -/

section

namespace PolylogExtractors.Amplify
namespace Almost

open Finset
open scoped symmDiff

variable {ι : Type} [DecidableEq ι]

/-- The sign of the membership bit. -/
@[expose] def bitSign (I : Finset ι) (j : ι) : ℤ := if j ∈ I then -1 else 1

theorem bitSign_add (I K : Finset ι) (j : ι) :
    bitSign (I ∆ K) j = bitSign I j * bitSign K j := by
  by_cases h : j ∈ I <;> by_cases k : j ∈ K <;> simp [bitSign, mem_symmDiff, h, k]

/-- The sign of the parity of the bits in a row. -/
@[expose] def parity (w I : Finset ι) : ℤ := ∏ j ∈ w, bitSign I j

theorem parity_add (w I K : Finset ι) :
    parity w (I ∆ K) = parity w I * parity w K := by
  simp only [parity, bitSign_add, prod_mul_distrib]

private theorem parity_comm (w I : Finset ι) : parity w I = parity I w := by
  simp only [parity, bitSign, prod_ite_mem, inter_comm]

theorem parity_cases (w I : Finset ι) : parity w I = 1 ∨ parity w I = -1 := by
  induction w using Finset.induction_on with
  | empty => simp [parity]
  | @insert j w hj ih =>
    rw [parity, prod_insert hj, ← parity]
    rcases ih with h | h <;> by_cases k : j ∈ I <;> simp [h, bitSign, k]

variable [Fintype ι]

theorem sum_translate {R : Type} [AddCommMonoid R] (f : Finset ι → R) (I : Finset ι) :
    (∑ K, f (I ∆ K)) = ∑ K, f K :=
  Equiv.sum_comp ((symmDiff_right_involutive I).toPerm _) f

local notation "N" => (Fintype.card (Finset ι) : ℤ)

private theorem orthogonal (I K : Finset ι) :
    (∑ w, parity w I * parity w K) = if I = K then N else 0 := by
  simp_rw [← parity_add]
  by_cases h : I = K
  · subst K
    simp [parity, bitSign]
  rw [ite_eq_right h]
  obtain ⟨j, hj⟩ := symmDiff_nonempty.mpr h
  have flip (w : Finset ι) : parity ({j} ∆ w) (I ∆ K) = -parity w (I ∆ K) := by
    rw [parity_comm, parity_add, parity_comm (I ∆ K) {j}, parity_comm (I ∆ K) w]
    simp [parity, bitSign, hj]
  have e := sum_translate (fun w => parity w (I ∆ K)) {j}
  simp only [flip, sum_neg_distrib] at e
  omega

private def coeff (f : Finset ι → ℤ) (w : Finset ι) : ℤ := ∑ I, f I * parity w I

private theorem inverse (f : Finset ι → ℤ) (I : Finset ι) :
    (∑ w, coeff f w * parity w I) = N * f I := by
  simp only [coeff, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, orthogonal]
  simp [mul_ite, mul_comm]

private theorem pairing (f g : Finset ι → ℤ) :
    (∑ w, g w * coeff f w) = ∑ I, f I * ∑ w, g w * parity w I := by
  simp only [coeff, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun I _ => sum_congr rfl fun w _ => mul_left_comm _ _ _

private theorem correlation (f : Finset ι → ℤ) (I : Finset ι) :
    (∑ w, (coeff f w * coeff f w) * parity w I) =
      N * ∑ K, f K * f (I ∆ K) := by
  calc
    _ = ∑ w, (coeff f w * parity w I) * coeff f w :=
      sum_congr rfl fun w _ => mul_right_comm _ _ _
    _ = _ := by
      rw [pairing, mul_sum]
      refine sum_congr rfl fun K _ => ?_
      simp_rw [mul_assoc, ← parity_add, inverse]
      exact mul_left_comm _ _ _

/-- The best parity has correlation at least the acceptance bias.
All sums are unnormalized. -/
theorem blr (f : Finset ι → ℤ) (hf : ∀ I, f I * f I = 1) :
    ∃ w, (∑ I, ∑ K, f I * (f K * f (I ∆ K))) ≤ N * ∑ I, f I * parity w I := by
  obtain ⟨w, _, hw⟩ := exists_max_image univ (coeff f) univ_nonempty
  have parseval : (∑ u, coeff f u * coeff f u) = N * N := by
    rw [pairing]
    simp_rw [inverse, ← mul_left_comm (N : ℤ), hf, mul_one]
    rw [sum_const, card_univ, nsmul_eq_mul]
  have pos : 0 < N := Int.natCast_pos.mpr Fintype.card_pos
  refine ⟨w, le_of_mul_le_mul_left ?_ pos⟩
  calc
    _ = ∑ u, (coeff f u * coeff f u) * coeff f u := by
      rw [pairing, mul_sum]
      refine sum_congr rfl fun I _ => ?_
      rw [correlation, ← mul_sum, mul_left_comm]
    _ ≤ ∑ u, (coeff f u * coeff f u) * coeff f w :=
      sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hw u (mem_univ _)) (mul_self_nonneg _)
    _ = _ := by rw [← sum_mul, parseval, mul_assoc]; rfl

end Almost
end PolylogExtractors.Amplify

end

/-! ## Uniform approximation by a parity map -/

section

namespace PolylogExtractors.Amplify
namespace Almost

open Finset
open scoped symmDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem sum_sign (S : Finset ι) :
    (∑ j, bitSign S j) = (Fintype.card ι : ℤ) - 2 * S.card := by
  have eq (j : ι) : bitSign S j = 1 - 2 * (if j ∈ S then 1 else 0 : ℤ) := by
    by_cases h : j ∈ S <;> simp [bitSign, h]
  simp_rw [eq, sum_sub_distrib, ← mul_sum]
  simp

private theorem bias_to_card (U V : Finset ι → Finset ι → Finset ι)
    (h : ∀ j, (∑ I, ∑ K, bitSign (U I K) j) ≤ ∑ I, ∑ K, bitSign (V I K) j) :
    (∑ I, ∑ K, (V I K).card) ≤ ∑ I, ∑ K, (U I K).card := by
  have e := sum_le_sum (s := univ) fun j _ => h j
  conv_lhs at e => rw [← sum_comm_cycle]
  conv_rhs at e => rw [← sum_comm_cycle]
  simp only [sum_sign, sum_sub_distrib, ← mul_sum, ← Nat.cast_sum] at e
  omega

/-- Apply the linearity test to each output bit and assemble the chosen parities. -/
private theorem linear_average (J : Finset ι → Finset ι) :
    ∃ L : Finset ι → Finset ι, (∀ I K, L (I ∆ K) = L I ∆ L K) ∧
      (∑ _ : Finset ι, ∑ I, (J I ∆ L I).card) ≤
        ∑ I, ∑ K, (J (I ∆ K) ∆ (J I ∆ J K)).card := by
  have hf (j : ι) (I : Finset ι) : bitSign (J I) j * bitSign (J I) j = 1 := by
    by_cases h : j ∈ J I <;> simp [bitSign, h]
  choose w hw using fun j => blr (fun I => bitSign (J I) j) (hf j)
  let L := fun I => univ.filter fun j => parity (w j) I = -1
  have sign (I : Finset ι) (j : ι) : bitSign (L I) j = parity (w j) I := by
    rcases parity_cases (w j) I with h | h <;> simp [bitSign, L, h]
  refine ⟨L, ?_, bias_to_card (fun I K => J (I ∆ K) ∆ (J I ∆ J K))
    (fun _ I => J I ∆ L I) ?_⟩
  · intro I K
    ext j
    have eq : bitSign (L (I ∆ K)) j = bitSign (L I ∆ L K) j := by
      rw [bitSign_add, sign, sign, sign, parity_add]
    by_cases h : j ∈ L (I ∆ K) <;> by_cases k : j ∈ L I ∆ L K <;>
      simp [bitSign, h, k] at eq ⊢
  · intro j
    have eq (I K : Finset ι) : bitSign (J (I ∆ K) ∆ (J I ∆ J K)) j =
        bitSign (J I) j * (bitSign (J K) j * bitSign (J (I ∆ K)) j) := by
      rw [bitSign_add, bitSign_add, mul_comm, mul_assoc]
    simp_rw [eq]
    simp only [bitSign_add, sign, sum_const, card_univ, nsmul_eq_mul]
    exact hw j

omit [Fintype ι] in
theorem triangle (A B C : Finset ι) :
    (A ∆ C).card ≤ (A ∆ B).card + (B ∆ C).card :=
  (card_le_card (symmDiff_triangle A B C)).trans (card_union_le _ _)

omit [Fintype ι] in
private theorem translate_bound (A B C D T : Finset ι) :
    (A ∆ B).card ≤ (T ∆ (A ∆ C)).card + (T ∆ (B ∆ D)).card + (C ∆ D).card := by
  have h := triangle (A ∆ C) T (B ∆ D)
  rw [symmDiff_comm (A ∆ C) T, symmDiff_symmDiff_symmDiff_comm] at h
  have k := triangle (A ∆ B) (C ∆ D) ⊥
  rw [symmDiff_bot, symmDiff_bot] at k
  exact k.trans (Nat.add_le_add_right h _)

theorem cancel_sum {α : Type} [Fintype α] [Nonempty α] {a b : ℕ}
    (h : (∑ _ : α, a) ≤ ∑ _ : α, b) : a ≤ b := by
  simp only [sum_const, card_univ, Nat.nsmul_eq_mul] at h
  exact Nat.le_of_mul_le_mul_left h Fintype.card_pos

/-- Translate by each fixed input and average the two remaining parity errors. -/
theorem linear_approx (J : Finset ι → Finset ι) {m r : ℕ}
    (hadd : ∀ I K, (J (I ∆ K) ∆ (J I ∆ J K)).card * m ≤ 3 * r) :
    ∃ L : Finset ι → Finset ι, (∀ I K, L (I ∆ K) = L I ∆ L K) ∧
      ∀ I, (J I ∆ L I).card * m ≤ 9 * r := by
  obtain ⟨L, hL, avg⟩ := linear_average J
  let cost := fun I => (J I ∆ L I).card * m
  have mean : (∑ I, cost I) ≤ ∑ _ : Finset ι, 3 * r := by
    apply cancel_sum (α := Finset ι)
    have e := Nat.mul_le_mul_right m avg
    simp only [sum_mul] at e
    exact e.trans (sum_le_sum fun I _ => sum_le_sum fun K _ => hadd I K)
  refine ⟨L, hL, fun I => cancel_sum (α := Finset ι) ?_⟩
  have bound (K : Finset ι) : cost I ≤ 3 * r + cost (I ∆ K) + cost K := by
    have h := translate_bound (J I) (L I) (J K) (L K) (J (I ∆ K))
    rw [← hL] at h
    have e := Nat.mul_le_mul_right m h
    rw [Nat.add_mul, Nat.add_mul] at e
    exact e.trans (Nat.add_le_add_right (Nat.add_le_add_right (hadd I K) _) _)
  refine (sum_le_sum fun K _ => bound K).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_translate cost I]
  exact (Nat.add_le_add (Nat.add_le_add_left mean _) mean).trans_eq (by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by omega)

end Almost
end PolylogExtractors.Amplify

end

/-! ## Counting rows that fail to preserve intersection -/

section

namespace PolylogExtractors.Amplify
namespace Almost

open Finset
open scoped symmDiff

variable {ι : Type} [DecidableEq ι]

private theorem inter_add (A B C : Finset ι) :
    (A ∆ B) ∩ C = (A ∩ C) ∆ (B ∩ C) :=
  inf_symmDiff_distrib_right A B C

private theorem inter_bound (A B C D : Finset ι) :
    ((A ∩ B) ∆ (C ∩ D)).card ≤ (A ∆ C).card + (B ∆ D).card := by
  refine (triangle _ (C ∩ B) _).trans ?_
  rw [← inter_add, inter_comm C B, inter_comm C D, ← inter_add]
  exact Nat.add_le_add (card_le_card inter_subset_left) (card_le_card inter_subset_left)

/-- The set of output rows where the product identity fails. -/
@[expose] def defect (L : Finset ι → Finset ι) (I K : Finset ι) :=
  L (I ∩ K) ∆ (L I ∩ L K)

private theorem defect_add (L : Finset ι → Finset ι)
    (hL : ∀ I K, L (I ∆ K) = L I ∆ L K) (A B C : Finset ι) :
    defect L (A ∆ B) C = defect L A C ∆ defect L B C := by
  unfold defect
  rw [inter_add, hL, hL, inter_add, symmDiff_symmDiff_symmDiff_comm]

private theorem defect_bound (J L : Finset ι → Finset ι) {m r : ℕ}
    (h : ∀ I, (J I ∆ L I).card * m ≤ 9 * r)
    (hmul : ∀ I K, (J (I ∩ K) ∆ (J I ∩ J K)).card * m ≤ 3 * r) (I K : Finset ι) :
    (defect L I K).card * m ≤ 30 * r := by
  have t := triangle (L (I ∩ K)) (J (I ∩ K)) (L I ∩ L K)
  rw [symmDiff_comm (L (I ∩ K)) (J (I ∩ K))] at t
  have u := (triangle (J (I ∩ K)) (J I ∩ J K) (L I ∩ L K)).trans
    (Nat.add_le_add_left (inter_bound _ _ _ _) _)
  have v := Nat.mul_le_mul_right m (t.trans (Nat.add_le_add_left u _))
  simp only [Nat.add_mul] at v
  unfold defect
  have a := h (I ∩ K)
  have b := h I
  have c := h K
  have d := hmul I K
  omega

variable [Fintype ι]

/-- Each row that occurs at all occurs on at least half the inputs, by translation
by any witness. A union bound on the translated pair suffices. -/
private theorem support_bound (F : Finset ι → Finset ι) {m b : ℕ}
    (hadd : ∀ A B, F (A ∆ B) ⊆ F A ∪ F B) (hb : ∀ I, (F I).card * m ≤ b) :
    (univ.biUnion F).card * m ≤ 2 * b := by
  let S := univ.biUnion F
  let bit := fun (T : Finset ι) (j : ι) => (if j ∈ T then 1 else 0 : ℕ)
  have row (j : ι) : (∑ _ : Finset ι, bit S j) ≤ ∑ I, (bit (F I) j + bit (F I) j) := by
    by_cases hj : j ∈ S
    · obtain ⟨K, _, hk⟩ := mem_biUnion.mp hj
      rw [sum_add_distrib]
      conv_rhs => lhs; rw [← sum_translate (fun I => bit (F I) j) K]
      rw [← sum_add_distrib]
      refine sum_le_sum fun I _ => ?_
      have u : j ∈ F (K ∆ I) ∪ F I :=
        hadd (K ∆ I) I (by rwa [symmDiff_symmDiff_cancel_right])
      rcases mem_union.mp u with h | h <;> simp [bit, h, hj]
    · simp [bit, hj]
  have count (T : Finset ι) : (∑ j, bit T j) = T.card :=
    (card_eq_sum_ite (subset_univ T)).symm
  have all := sum_le_sum (s := univ) fun j _ => row j
  conv_lhs at all => rw [sum_comm]
  conv_rhs at all => rw [sum_comm]
  have e := Nat.mul_le_mul_right m all
  simp only [sum_add_distrib, count, Nat.add_mul, sum_mul] at e
  apply cancel_sum (α := Finset ι)
  rw [two_mul, sum_add_distrib]
  exact e.trans (Nat.add_le_add (sum_le_sum fun I _ => hb I) (sum_le_sum fun I _ => hb I))

/-- Each nonzero bilinear row fails on at least a quarter of all pairs. -/
theorem bad_rows (J L : Finset ι → Finset ι) {m r : ℕ}
    (hL : ∀ I K, L (I ∆ K) = L I ∆ L K) (h : ∀ I, (J I ∆ L I).card * m ≤ 9 * r)
    (hmul : ∀ I K, (J (I ∩ K) ∆ (J I ∩ J K)).card * m ≤ 3 * r) :
    (univ.biUnion fun I => univ.biUnion (defect L I)).card * m ≤ 120 * r := by
  have comm (I K : Finset ι) : defect L I K = defect L K I := by
    unfold defect
    rw [inter_comm I K, inter_comm (L I) (L K)]
  have inner (I : Finset ι) : (univ.biUnion (defect L I)).card * m ≤ 2 * (30 * r) := by
    refine support_bound _ ?_ (defect_bound J L h hmul I)
    intro A B
    rw [comm, defect_add L hL, comm A I, comm B I]
    exact symmDiff_subset_union
  refine (support_bound _ ?_ inner).trans (by omega)
  intro A B j hj
  obtain ⟨K, hk, hj⟩ := mem_biUnion.mp hj
  rw [defect_add L hL] at hj
  rw [← biUnion_union]
  exact mem_biUnion.mpr ⟨K, hk, symmDiff_subset_union hj⟩

end Almost
end PolylogExtractors.Amplify

end
