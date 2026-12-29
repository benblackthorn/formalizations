module

public import Cyc22ActualPureFourierFlatParityClosure
public import Cyc22ActualPureFourierPrimeSupportBound
public import Mathlib.Data.Finset.Sum
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

/-! A single actual coordinate coloop from a pure Fourier relation on a flat with at most eleven
original Fourier labels and odd coordinate width. The flat closure fills a whole Fourier parity.
The width bound makes that parity the entire selected Fourier shore. The two halves of an odd
coordinate mask cannot match antipodally; a two-probe evaluation separates the sole selected
coordinate in one pair from its original deleted span. No mixed cap-ten, opposite-shore
exchange, rank floor, or census. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

private theorem c22_oddCoordinateWidth_has_single_antipodal_pair (E : Finset FourierTag22)
    (hOdd : E.toLeft.card % 2 = 1) :
    ∃ a : Fin 11,
      (Sum.inl (c22AntipodalLowSite a) ∈ E ∧ Sum.inl (c22AntipodalHighSite a) ∉ E) ∨
      (Sum.inl (c22AntipodalHighSite a) ∈ E ∧ Sum.inl (c22AntipodalLowSite a) ∉ E) := by
  classical
  by_contra hNone
  have hPair (a : Fin 11) :
      Sum.inl (c22AntipodalLowSite a) ∈ E ↔ Sum.inl (c22AntipodalHighSite a) ∈ E := by
    constructor
    · intro hL
      by_contra hH
      exact hNone ⟨a, Or.inl ⟨hL, hH⟩⟩
    · intro hH
      by_contra hL
      exact hNone ⟨a, Or.inr ⟨hH, hL⟩⟩
  let I := E.toLeft
  let X := I.filter (fun a : Fin 22 => a.val < 11)
  let Y := I.filter (fun a : Fin 22 => ¬ a.val < 11)
  let lo (a : Fin 22) (ha : a ∈ X) : Fin 11 := ⟨a.val, (Finset.mem_filter.mp ha).2⟩
  let hi (a : Fin 22) : Fin 11 := ⟨a.val - 11, by have h := a.isLt; omega⟩
  let f (a : Fin 22) (ha : a ∈ X) : Fin 22 := c22AntipodalHighSite (lo a ha)
  let g (a : Fin 22) (_ : a ∈ Y) : Fin 22 := c22AntipodalLowSite (hi a)
  have hHigh (a : Fin 22) (ha : a ∈ Y) : c22AntipodalHighSite (hi a) = a := by
    have hBound : ¬ a.val < 11 := (Finset.mem_filter.mp ha).2
    apply Fin.ext
    change a.val - 11 + 11 = a.val
    omega
  have hf (a : Fin 22) (ha : a ∈ X) : f a ha ∈ Y := by
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_toLeft.mpr
      apply (hPair (lo a ha)).mp
      have hLow : c22AntipodalLowSite (lo a ha) = a := Fin.ext rfl
      rw [hLow]
      exact Finset.mem_toLeft.mp (Finset.mem_filter.mp ha).1
    · change ¬ a.val + 11 < 11
      omega
  have hg (a : Fin 22) (ha : a ∈ Y) : g a ha ∈ X := by
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_toLeft.mpr
      apply (hPair (hi a)).mpr
      rw [hHigh a ha]
      exact Finset.mem_toLeft.mp (Finset.mem_filter.mp ha).1
    · exact (hi a).isLt
  have hCard : X.card = Y.card := by
    refine Finset.card_bij' f g hf hg ?_ ?_
    · intro a ha
      apply Fin.ext
      change a.val + 11 - 11 = a.val
      omega
    · intro a ha
      apply Fin.ext
      change a.val - 11 + 11 = a.val
      have hBound : ¬ a.val < 11 := (Finset.mem_filter.mp ha).2
      omega
  have hTotal : X.card + Y.card = I.card :=
    Finset.card_filter_add_card_filter_not (s := I) (fun a : Fin 22 => a.val < 11)
  change I.card % 2 = 1 at hOdd
  omega

private theorem c22_selected_fourier_sameParity_of_width_le_eleven (q : C22ProjectiveRoot)
    (E : Finset FourierTag22) (c : FourierTag22 → ℂ) (s : Fin 2) (hc : c ≠ 0)
    (hRel : (∑ i : FourierTag22, c i • (c22PhysicalProjectiveDecone q).form i) = 0)
    (hParity : ∀ j : Fin 22, c (Sum.inr j) ≠ 0 → j.val % 2 = s.val)
    (hSelected : ∀ i : FourierTag22, c i ≠ 0 → i ∈ E)
    (hFlat : IsLabelRankFlat (c22PhysicalProjectiveDecone q).centralRank E)
    (hWidth : E.toRight.card ≤ 11) :
    ∀ j : Fin 22, Sum.inr j ∈ E → j.val % 2 = s.val := by
  classical
  let A := (Finset.univ : Finset (ZMod 11)).map (c22FourierParityEmbedding s)
  have hCard : A.card = 11 := by simp only [A, Finset.card_map, Finset.card_univ, ZMod.card]
  have hA : ∀ j ∈ A, j.val % 2 = s.val := by
    intro j hj
    obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hj
    change (2 * r.val + s.val) % 2 = s.val
    have hs := s.isLt
    omega
  have hSub : A ⊆ E.toRight := by
    intro j hj
    exact Finset.mem_toRight.mpr (c22Actual_sameParity_fourierTag_mem_of_pureRelation_of_flat
      q E c s hc hRel hParity hSelected hFlat j (hA j hj))
  have hEq : A = E.toRight :=
    Finset.eq_of_subset_of_card_le hSub (by simpa only [hCard] using hWidth)
  intro j hj
  have hJ : j ∈ E.toRight := Finset.mem_toRight.mpr hj
  have hjA : j ∈ A := by rw [hEq]; exact hJ
  exact hA j hjA

private theorem c22_single_selected_antipode_rank_drop (q : C22ProjectiveRoot)
    (E : Finset FourierTag22) (s : Fin 2) (a : Fin 11) (b : Fin 22)
    (hb : b = c22AntipodalLowSite a ∨ b = c22AntipodalHighSite a)
    (hB : Sum.inl b ∈ E)
    (hOnly : ∀ d : Fin 22, (d = c22AntipodalLowSite a ∨ d = c22AntipodalHighSite a) →
      Sum.inl d ∈ E → d = b)
    (hFourier : ∀ j : Fin 22, Sum.inr j ∈ E → j.val % 2 = s.val) :
    (c22PhysicalProjectiveDecone q).centralRank (E.erase (Sum.inl b)) <
      (c22PhysicalProjectiveDecone q).centralRank E := by
  classical
  let D := c22PhysicalProjectiveDecone q
  let L := c22AntipodalLowSite a
  let H := c22AntipodalHighSite a
  let σ : ℂ := (-1 : ℂ) ^ s.val
  let x : C22ProjectivePoint := coordinateVector H - σ • coordinateVector L
  have hLH : L ≠ H := by
    intro h
    have hv := congrArg Fin.val h
    change a.val = a.val + 11 at hv
    omega
  have hAtL : x L = -σ := by
    simp only [x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coordinateVector_of_ne hLH,
      coordinateVector_same, mul_one, zero_sub]
  have hAtH : x H = 1 := by
    simp only [x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coordinateVector_same,
      coordinateVector_of_ne (Ne.symm hLH), mul_zero, sub_zero]
  have hAtOther (d : Fin 22) (hdL : d ≠ L) (hdH : d ≠ H) : x d = 0 := by
    simp only [x, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coordinateVector_of_ne hdL,
      coordinateVector_of_ne hdH, mul_zero, sub_zero]
  have hAtFourier (j : Fin 22) (hj : Sum.inr j ∈ E) : D.form (Sum.inr j) x = 0 := by
    have hTwo : (-1 : ℂ) ^ (2 : ℕ) = 1 := by simp [pow_two]
    have hSign : (-1 : ℂ) ^ j.val = σ := by
      calc
        _ = (-1 : ℂ) ^ (j.val % 2 + 2 * (j.val / 2)) :=
          congrArg (fun n : ℕ => (-1 : ℂ) ^ n) (Nat.mod_add_div j.val 2).symm
        _ = _ := by rw [pow_add, pow_mul, hTwo, one_pow, mul_one, hFourier j hj]
    change D.form (Sum.inr j) (coordinateVector H - σ • coordinateVector L) = 0
    rw [map_sub, map_smul, smul_eq_mul]
    change D.coefficient (Sum.inr j) (c22AntipodalHighSite a) -
      σ * D.coefficient (Sum.inr j) (c22AntipodalLowSite a) = 0
    rw [c22PhysicalFourier_antipodal_coefficient q j a, hSign, sub_self]
  let ev : C22ProjectiveForm →ₗ[ℂ] ℂ :=
    { toFun := fun f => f x
      map_add' := fun f g => LinearMap.add_apply f g x
      map_smul' := fun r f => LinearMap.smul_apply r f x }
  let P := labelledSpan ℂ D.form (E.erase (Sum.inl b))
  let W := labelledSpan ℂ D.form E
  have hKer : P ≤ ev.ker := by
    unfold P labelledSpan
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hi
    apply LinearMap.mem_ker.mpr
    change D.form i x = 0
    cases i with
    | inl d =>
      have hOther (h : d = L ∨ d = H) : False :=
        hne (congrArg (fun u : Fin 22 => (Sum.inl u : FourierTag22)) (hOnly d h hmem))
      rw [c22PhysicalProjective_coordinate_is_projection q d]
      exact hAtOther d (fun h => hOther (Or.inl h)) (fun h => hOther (Or.inr h))
    | inr j => exact hAtFourier j hmem
  have hNot : D.form (Sum.inl b) ∉ P := by
    intro h
    have hx : D.form (Sum.inl b) x = 0 := LinearMap.mem_ker.mp (hKer h)
    rw [c22PhysicalProjective_coordinate_is_projection q b] at hx
    change x b = 0 at hx
    rcases hb with hbL | hbH
    · change b = L at hbL
      rw [hbL, hAtL] at hx
      exact (neg_ne_zero.mpr (pow_ne_zero _ (by simp : (-1 : ℂ) ≠ 0))) hx
    · change b = H at hbH
      rw [hbH, hAtH] at hx
      exact one_ne_zero hx
  have hLe : P ≤ W := labelledSpan_mono ℂ D.form (Finset.erase_subset (Sum.inl b) E)
  have hNotLe : ¬ W ≤ P := by
    intro h
    apply hNot
    apply h
    unfold W labelledSpan
    exact Submodule.subset_span ⟨⟨Sum.inl b, hB⟩, rfl⟩
  let : Module.Finite ℂ C22ProjectiveForm :=
    Module.Finite.of_basis ((Pi.basisFun ℂ (Fin 22)).dualBasis)
  exact Submodule.finrank_strictMono (lt_of_le_not_ge hLe hNotLe)

/-- The single coloop is an original coordinate tag. Width is a bound
on the actual selected Fourier shore, and oddness is on the actual
selected coordinate shore, not on the support of one relation. -/
theorem c22Actual_coordinate_coloop_of_pureFourierRelation_of_odd_left_width
    (q : C22ProjectiveRoot) (E : Finset FourierTag22) (c : FourierTag22 → ℂ)
    (s : Fin 2) (hc : c ≠ 0)
    (hRel : (∑ i : FourierTag22, c i • (c22PhysicalProjectiveDecone q).form i) = 0)
    (hParity : ∀ j : Fin 22, c (Sum.inr j) ≠ 0 → j.val % 2 = s.val)
    (hSelected : ∀ i : FourierTag22, c i ≠ 0 → i ∈ E)
    (hFlat : IsLabelRankFlat (c22PhysicalProjectiveDecone q).centralRank E)
    (hWidth : E.toRight.card ≤ 11) (hOdd : E.toLeft.card % 2 = 1) :
    ∃ b : Fin 22, Sum.inl b ∈ E ∧
      (c22PhysicalProjectiveDecone q).centralRank (E.erase (Sum.inl b)) <
        (c22PhysicalProjectiveDecone q).centralRank E := by
  have hFourier := c22_selected_fourier_sameParity_of_width_le_eleven
    q E c s hc hRel hParity hSelected hFlat hWidth
  obtain ⟨a, hPair⟩ := c22_oddCoordinateWidth_has_single_antipodal_pair E hOdd
  rcases hPair with ⟨hL, hH⟩ | ⟨hH, hL⟩
  · refine ⟨c22AntipodalLowSite a, hL, c22_single_selected_antipode_rank_drop
      q E s a _ (Or.inl rfl) hL ?_ hFourier⟩
    intro d hd hm
    rcases hd with h | h
    · exact h
    · exact (hH (h ▸ hm)).elim
  · refine ⟨c22AntipodalHighSite a, hH, c22_single_selected_antipode_rank_drop
      q E s a _ (Or.inr rfl) hH ?_ hFourier⟩
    intro d hd hm
    rcases hd with h | h
    · exact (hL (h ▸ hm)).elim
    · exact h

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
