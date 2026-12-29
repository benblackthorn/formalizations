module

public import RFT41C14TwoCount
public import RFT41C14Pair

public section

/- The C14 Pair prefix supplies phase_twin, packed_count, and the earlier C14 Select
paired_bound and sorted_rank. No boundary conclusion, finite rank receipt or numerical bin is
imported. -/
open RF.T41.Fourteen.Newton.JZero renaming spin → paritySign

noncomputable section
namespace RF.T41.Fourteen.Rows
open RF.T41.Cyclic RF.T41.Fourteen.Newton
open scoped Classical

theorem pure_bit {U : Side} (h : OneResidue 2 U) :
    ∃ b : Bool, ∀ i ∈ U, bit i = b := by
  by_cases hu : U.Nonempty
  · obtain ⟨x,hx⟩ := hu
    refine ⟨bit x,?_⟩
    intro i hi
    unfold bit
    rw [h i hi x hx]
  · exact ⟨false,fun i hi => False.elim (hu ⟨i,hi⟩)⟩

theorem width_of_bit {U : Side} {b : Bool} (h : ∀ i ∈ U, bit i = b) :
    width U b = U.card := by
  have a : layer U b = U := by
    ext i
    rw [layer,Finset.mem_filter]
    exact ⟨fun w => w.1, fun w => ⟨w,h i w⟩⟩
  rw [width,a]

theorem mixed_width {U : Side} (h : ¬OneResidue 2 U) (b : Bool) :
    0 < width U b := by
  by_contra bad
  have emp : layer U b = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos bad)
  have opp (i : Label) (hi : i ∈ U) : bit i ≠ b := by
    intro eq
    have z : i ∈ layer U b := Finset.mem_filter.mpr ⟨hi,eq⟩
    rw [emp] at z
    exact Finset.notMem_empty i z
  have only : ∀ x y b : Bool, x ≠ b → y ≠ b → x=y := by decide
  apply h
  intro x hx y hy
  exact bit_eq x y (only _ _ b (opp x hx) (opp y hy))

theorem packed_limits (V : Side) :
    (packed V).card ≤ V.card ∧ V.card ≤ 2*(packed V).card ∧ (packed V).card ≤ 7 := by
  have inc : paired V ⊆ packed V := by
    intro x hx
    obtain ⟨b,h,_⟩ := (paired_mem V x).mp hx
    exact (packed_mem V x).mpr ⟨b,Or.inl h⟩
  have x := Finset.card_le_card inc
  have y := packed_count V
  have z := width_cap (packed V) false
  rw [width_of_bit (fun i hi => ((packed_mem V i).mp hi).1)] at z
  omega

theorem packed_pure {U : Side} (h : OneResidue 2 U) : (packed U).card = U.card := by
  obtain ⟨e,he⟩ := pure_bit h
  have emp : paired U = ∅ := by
    ext i
    simp only [paired_mem,Finset.notMem_empty,iff_false]
    rintro ⟨_,a,b⟩
    have f := he _ b
    rw [twin_bit,he _ a] at f
    cases e <;> simp at f
  have k := packed_count U
  rw [emp,Finset.card_empty,Nat.add_zero] at k
  exact k

/-- Each requested column is present, or its twin is. On one row
parity the replacement is multiplication by just one global sign. -/
private theorem covered_le {q : ℂ} (hq : IsPrimitiveRoot q 14)
    (U T V : Side) (e : Bool) (hu : ∀ i ∈ U, bit i=e)
    (cover : ∀ j ∈ T, j ∈ V ∨ twin j ∈ V) :
    (physical q U T).rank ≤ (physical q U V).rank := by
  let pick : ↥T → ↥V := fun j =>
    if h : j.val ∈ V then ⟨j.val,h⟩ else ⟨twin j.val,(cover _ j.property).resolve_left h⟩
  let coeff : ↥T → ℂ := fun j => if j.val ∈ V then 1 else paritySign e
  let C : Matrix ↥V ↥T ℂ :=
    Matrix.of fun v j => if v = pick j then coeff j else 0
  have eq : physical q U T = physical q U V * C := by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (pick j)]
    · change phase q i.val j.val =
        phase q i.val (pick j).val * (if pick j = pick j then coeff j else 0)
      rw [ite_eq_left rfl]
      by_cases h : j.val ∈ V
      · simp [pick,coeff,h]
      · have z := phase_twin hq i.val (twin j.val)
        rw [twin_twin,hu _ i.property,mul_comm] at z
        simpa [pick,coeff,h] using z
    · intro v _ ne
      simp [C,ne]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  rw [eq]
  exact Matrix.rank_mul_le_left _ _

theorem actual_swap (q : ℂ) (U V : Side) : actual q (U,V) = actual q (V,U) := by
  have h : physical q U V = (physical q V U).transpose := by
    ext i j
    change q^(i.val.val*j.val.val) = q^(j.val.val*i.val.val)
    rw [Nat.mul_comm]
  change (physical q U V).rank = (physical q V U).rank
  rw [h,Matrix.rank_transpose]

/-- All sizes and either pure parity. No disjointness of other labels. -/
theorem pure_rank {q : ℂ} (hq : IsPrimitiveRoot q 14) {U : Side}
    (V : Side) (hu : OneResidue 2 U) :
    actual q (U,V) = min U.card (packed V).card := by
  obtain ⟨e,he⟩ := pure_bit hu
  have left := covered_le hq U V (packed V) e he (by
    intro j hj
    cases h : bit j
    · exact Or.inl ((packed_mem V j).mpr ⟨h,Or.inl hj⟩)
    · exact Or.inr ((packed_mem V (twin j)).mpr
        ⟨by rw [twin_bit,h]; rfl,Or.inr (by rw [twin_twin]; exact hj)⟩))
  have right := covered_le hq U (packed V) V e he (fun i hi => ((packed_mem V i).mp hi).2)
  change (physical q U V).rank = _
  rw [le_antisymm left right]
  apply le_antisymm
  · apply le_min
    · simpa using Matrix.rank_le_card_height (physical q U (packed V))
    · simpa using Matrix.rank_le_card_width (physical q U (packed V))
  · have h := paired_bound hq U (packed V) e false
    have z : width (packed V) false = (packed V).card :=
      width_of_bit (fun i hi => ((packed_mem V i).mp hi).1)
    rw [width_of_bit he,z] at h
    omega

/-- Positive part of the width minus the packed size at the prescribed mask size. -/
@[expose] def press (s t : ℕ) (V : Side) : ℤ :=
  if V.card = t then ((s - (packed V).card : ℕ) : ℤ) else 0

/-- Sum of the packed-size deficits over all masks. -/
@[expose] def pureWeight (s t : ℕ) : ℤ := ∑ V : Side, press s t V

/-- Rank defect when both masks have mixed parity and the specified sizes. -/
@[expose] def mixedCell (q : ℂ) (s t : ℕ) (p : Masks) : ℤ :=
  if p.1.card = s ∧ p.2.card = t ∧ ¬OneResidue 2 p.1 ∧ ¬OneResidue 2 p.2
  then (defect (actual q) p : ℤ) else 0

/-- Total defect over mixed-parity mask pairs of fixed sizes. -/
@[expose] def mixed (q : ℂ) (s t : ℕ) : ℤ := ∑ p : Masks, mixedCell q s t p

private theorem split_cell {q : ℂ} (hq : IsPrimitiveRoot q 14)
    {s t : ℕ} (hst : s ≤ t) (U V : Side) :
    (if U.card = s ∧ V.card = t then (defect (actual q) (U,V) : ℤ) else 0) =
      indicator 2 s U * press s t V + press s s U * indicator 2 t V +
        mixedCell q s t (U,V) := by
  by_cases hu : U.card = s
  · by_cases hv : V.card = t
    · have d : defect (actual q) (U,V) = s - actual q (U,V) := by
        change min U.card V.card - actual q (U,V) = _
        rw [hu,hv,min_eq_left hst]
      by_cases a : OneResidue 2 U
      · have r := pure_rank hq V a
        have eq : defect (actual q) (U,V) = s - (packed V).card := by
          rw [d,r,hu]
          omega
        simp [hu,hv,a,indicator,press,mixedCell,eq,packed_pure a]
      · by_cases b : OneResidue 2 V
        · have r := pure_rank hq U b
          have eq : defect (actual q) (U,V) = s - (packed U).card := by
            rw [d,actual_swap,r,hv]
            omega
          simp [hu,hv,a,b,indicator,press,mixedCell,eq]
        · simp [hu,hv,a,b,indicator,press,mixedCell]
    · simp [hv,indicator,press,mixedCell]
  · simp [hu,indicator,press,mixedCell]

theorem separate {q : ℂ} (hq : IsPrimitiveRoot q 14) {s t : ℕ}
    (hs : 0 < s) (hst : s ≤ t) :
    mass q s t =
      (2 * ((7 : ℕ).choose s : ℤ)) * pureWeight s t +
      pureWeight s s * (2 * ((7 : ℕ).choose t : ℤ)) + mixed q s t := by
  unfold mass
  calc
    _ = ∑ p : Masks, (indicator 2 s p.1 * press s t p.2 +
          press s s p.1 * indicator 2 t p.2 + mixedCell q s t p) := by
      refine Finset.sum_congr rfl ?_
      rintro ⟨U,V⟩ _
      exact split_cell hq hst U V
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
        outer_sum (indicator 2 s) (press s t),outer_sum (press s s) (indicator 2 t),
        indicator_sum (by decide : 0 < 2) hs parity_card,
        indicator_sum (by decide : 0 < 2) (lt_of_lt_of_le hs hst) parity_card];
        simp only [pureWeight,mixed,Nat.cast_ofNat]

end RF.T41.Fourteen.Rows
