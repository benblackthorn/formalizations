module

public import PSCodeData
import PSHash
import Mathlib.Algebra.Field.ZMod

/-! Vanishing projected moments from a single binary dependence. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {a k s : ℕ}

private theorem small_fiber {r n c : ℕ} (hr : 0 < r) (hn : 2 * n ^ 2 < r)
    (hc : c ^ 2 * r * r ≤ r ^ 2 * (r + r)) : n * c < r := by
  rw [mul_assoc, ← sq, mul_comm (r ^ 2)] at hc
  have hsq : c ^ 2 ≤ r + r := Nat.le_of_mul_le_mul_right hc (Nat.pow_pos hr)
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    (n * c) ^ 2 = n ^ 2 * c ^ 2 := mul_pow _ _ _
    _ ≤ n ^ 2 * (r + r) := Nat.mul_le_mul_left _ hsq
    _ = 2 * n ^ 2 * r := by rw [mul_add, two_mul, add_mul]
    _ < r ^ 2 := by rw [sq r]; exact Nat.mul_lt_mul_of_pos_right hn hr

/-- The fiber bound forces more than n distinct images on a set of size 2^k. -/
private theorem large_hash_image {n : ℕ} (hn : 2 * n ^ 2 < 2 ^ k)
    (S : Finset (V a)) (hS : S.card = 2 ^ k) :
    ∃ P : V a →ₗ[F] V k, n < (S.image P).card := by
  have hpos : 0 < 2 ^ k := Nat.pow_pos Nat.two_pos
  have hfreq (y : V a) :
      (S.filter fun x => ∀ p ∈ Finset.univ, x p = y p).card * 2 ^ k ≤ S.card := by
    rw [hS]
    apply mul_le_of_le_one_left (Nat.zero_le _)
    apply Finset.card_le_one.mpr
    intro x hx z hz
    funext i
    exact ((Finset.mem_filter.mp hx).2 i (Finset.mem_univ _)).trans
      ((Finset.mem_filter.mp hz).2 i (Finset.mem_univ _)).symm
  obtain ⟨f, _, hf⟩ := linear_hash a a k (2 ^ k) S id Finset.univ hpos hfreq
  let P : V a →ₗ[F] V k := (Matrix.of f).mulVecLin
  have fiber (z : V k) : n * (S.filter fun x => P x = z).card < 2 ^ k := by
    apply small_fiber hpos hn
    rw [hS] at hf
    exact hf z
  have hmap : Set.MapsTo P S (S.image P) := by
    rw [Finset.coe_image]
    exact Set.mapsTo_image _ _
  refine ⟨P, (Nat.mul_lt_mul_right hpos).mp ?_⟩
  calc
    n * 2 ^ k = ∑ z ∈ S.image P, n * (S.filter fun x => P x = z).card := by
      rw [← Finset.mul_sum, ← Finset.card_eq_sum_card_fiberwise hmap, hS]
    _ < ∑ _z ∈ S.image P, 2 ^ k := by
      have hne := Finset.card_pos.mp (hpos.trans_eq hS.symm)
      exact Finset.sum_lt_sum_of_nonempty (hne.image P) fun z _ => fiber z
    _ = (S.image P).card * 2 ^ k := by rw [Finset.sum_const, smul_eq_mul]

/-- A dependence among the weighted vectors gives a nonempty support on which
all projected moments through degree s vanish. -/
private theorem vanishing_subset (P : V a →ₗ[F] V k) {U : Finset (V a)}
    (hU : a * Fintype.card (Term k s) < U.card) :
    ∃ T ⊆ U, T.Nonempty ∧ ∀ S : Term k s, codeMoment a k P T S.val = 0 := by
  let v (x : V a) (S : Term k s) : V a := mon (P x) S.val • x
  have dep : ¬LinearIndepOn F v (U : Set (V a)) := by
    intro hind
    have dim := LinearIndependent.fintype_card_le_finrank (ι := ↥U) hind
    rw [Fintype.card_coe, Module.finrank_pi_fintype] at dim
    apply hU.not_ge
    simpa only [V, Module.finrank_pi, Fintype.card_fin, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, mul_comm] using dim
  rw [linearIndepOn_finset_iff] at dep
  simp only [not_forall] at dep
  obtain ⟨c, hzero, x, hx, hcx⟩ := dep
  refine ⟨U.filter (fun y => c y ≠ 0), Finset.filter_subset _ _,
    ⟨x, Finset.mem_filter.mpr ⟨hx, hcx⟩⟩, ?_⟩
  have hsum : ∑ y ∈ U.filter (fun z => c z ≠ 0), v y = 0 := by
    refine Eq.trans ?_ hzero
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro y _
    rcases (show ∀ b : F, b = 0 ∨ b = 1 by decide) (c y) with hy | hy <;> simp [hy]
  intro S
  have h := congrFun hsum S
  rw [Finset.sum_apply] at h
  exact h

/-- Some positive-rank subset has an injective linear projection and vanishing
projected moments through the prescribed degree. -/
theorem code_moments : CodeMoments := by
  intro a k s hsize A hA
  obtain ⟨S, hSA, hS⟩ := Finset.exists_subset_card_eq hA
  obtain ⟨P, hP⟩ := large_hash_image hsize S hS
  have hsurj : Set.SurjOn P S (S.image P) := by
    rw [Finset.coe_image]
    exact Set.surjOn_image _ _
  obtain ⟨U, hUS, hinj, himage⟩ :=
    Finset.exists_subset_injOn_image_eq_of_surjOn _ _ hsurj
  rw [← himage, Finset.card_image_of_injOn hinj] at hP
  have hU : a * Fintype.card (Term k s) < (U.erase 0).card := by
    apply lt_of_lt_of_le _ Finset.pred_card_le_card_erase
    omega
  obtain ⟨T, hTU, ⟨x, hx⟩, hmom⟩ := vanishing_subset P hU
  have hsub : T ⊆ U := hTU.trans (Finset.erase_subset _ _)
  refine ⟨T, P, hsub.trans ((Finset.coe_subset.mp hUS).trans hSA), ?_,
    hinj.mono (Finset.coe_subset.mpr hsub), hmom⟩
  have hne : x ≠ 0 := (Finset.mem_erase.mp (hTU hx)).1
  rw [← finrank_span_singleton (K := F) hne]
  exact Submodule.finrank_mono (Submodule.span_mono (Set.singleton_subset_iff.mpr hx))

end PolynomialSums
