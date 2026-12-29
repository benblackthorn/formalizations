module

public import Cyc22BandEightNativeFourSectorMass
public import Cyc22BandEightZeroColumnRepeatPositiveTotal
public import Cyc22BandEightOneRepeatWholePositiveCount
import Cyc22SquareLossBudget
import Cyc22SquareKeys
import Cyc22PaleyBandEightRectangle

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming parity_cases → bits

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight.NativeFourSector

private theorem as_oriented {U : Shore} {k : ℕ} (hc : U.card = 8)
    (hk : 4 < k) :
    majority U = k ↔ ∃ a : Fin 2, (keys U a).card = k := by
  have total := key_total U
  rw [hc] at total
  rw [← key_majority U]
  constructor
  · intro h
    by_cases e : (keys U 0).card ≤ (keys U 1).card
    · exact ⟨1, (max_eq_right e).symm.trans h⟩
    · exact ⟨0, (max_eq_left (le_of_not_ge e)).symm.trans h⟩
  · rintro ⟨a, h⟩
    rcases bits a with rfl | rfl
    · rw [h] at total
      rw [h, max_eq_left (by omega)]
    · rw [h] at total
      rw [h, max_eq_right (by omega)]

private def forward (q : C22ProjectiveRoot) : Finset Masks :=
  (positiveSites q 8 8).filter fun T =>
    majority T.1 = 6 ∧ majority T.2 = 5

/-- The second shore cannot have two double keys at the same positive site:
   the actual rank bound gives 6 + doubles ≤ rank < 8. -/
private theorem second_double {q : C22ProjectiveRoot} {T : Masks}
    (h : T ∈ forward q) : doubles T.2 = 0 ∨ doubles T.2 = 1 := by
  obtain ⟨pos,first,_⟩ := Finset.mem_filter.mp h
  rcases T with ⟨U,V⟩
  obtain ⟨⟨hu,hv⟩,hf,hl⟩ := membership.mp pos
  change U.card = 8 at hu
  change V.card = 8 at hv
  obtain ⟨_,bound,_⟩ := positive_bounds (q := q) (U := U)
    (V := V) (by omega) hf hl
  rw [loss_sites] at hl
  dsimp only at first hl ⊢
  omega

private theorem one_as_filter (q : C22ProjectiveRoot) :
    OneRepeat.directedOneColumnRepeat65 q =
      (forward q).filter fun T => doubles T.2 = 1 := by
  classical
  ext T
  rcases T with ⟨U,V⟩
  constructor
  · intro h
    unfold OneRepeat.directedOneColumnRepeat65 at h
    obtain ⟨pos,hu,hv,hd,a,b,ha,hb⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr
        ⟨pos,(as_oriented (k := 6) hu (by decide)).mpr ⟨a,ha⟩,
          (as_oriented (k := 5) hv (by decide)).mpr ⟨b,hb⟩⟩, hd⟩
  · intro h
    obtain ⟨h0,hd⟩ := Finset.mem_filter.mp h
    obtain ⟨pos,hU,hV⟩ := Finset.mem_filter.mp h0
    obtain ⟨hu,hv⟩ := (membership.mp pos).1
    change U.card = 8 at hu
    change V.card = 8 at hv
    obtain ⟨a,ha⟩ := (as_oriented (k := 6) hu (by decide)).mp hU
    obtain ⟨b,hb⟩ := (as_oriented (k := 5) hv (by decide)).mp hV
    unfold OneRepeat.directedOneColumnRepeat65
    exact Finset.mem_filter.mpr ⟨pos,hu,hv,hd,a,b,ha,hb⟩

/-- Exact same-q physical partition; no numerical premise is added here. -/
theorem sixFive_actual (q : C22ProjectiveRoot) : SixFiveInput q := by
  classical
  have part : forward q =
      ((forward q).filter fun T => doubles T.2 = 0) ∪
      ((forward q).filter fun T => doubles T.2 = 1) := by
    ext T
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      rcases second_double h with e | e
      · exact Or.inl ⟨h,e⟩
      · exact Or.inr ⟨h,e⟩
    · rintro (⟨h,_⟩ | ⟨h,_⟩) <;> exact h
  have disj : Disjoint ((forward q).filter fun T => doubles T.2 = 0)
      ((forward q).filter fun T => doubles T.2 = 1) := by
    apply Finset.disjoint_left.mpr
    intro T h0 h1
    have e0 := (Finset.mem_filter.mp h0).2
    have e1 := (Finset.mem_filter.mp h1).2
    omega
  have zero :
      ((forward q).filter fun T => doubles T.2 = 0) =
        ConstantRows.positives65NoColumnRepeat q := by
    ext T
    simp only [forward, ConstantRows.positives65NoColumnRepeat,
      Finset.mem_filter, and_assoc]
  change (forward q).card = 1645600
  rw [part, Finset.card_union_of_disjoint disj, zero, ← one_as_filter,
    ConstantRows.labelled_positives65NoColumnRepeat,
    OneRepeat.directedOneColumnRepeat65_card]

end NativeFourSector
end BandEight

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
