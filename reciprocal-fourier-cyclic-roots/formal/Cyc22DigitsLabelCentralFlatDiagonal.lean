module

public import Cyc22SquareMirror
public import Cyc22ActualComplementFlatNoColoop
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Erase
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

/-- Only the pointwise support condition is requested here. -/
abbrev NoPositiveDiagonal (q : C22ProjectiveRoot) : Prop :=
  ∀ T ∈ squareMasks 11, loss q (sites T) = 1 →
    ∀ i : ℕ, 0 < i → lineBin q T ≠ (i,i)

private def diagonalTest (b : ℕ × ℕ) : ℤ :=
  if b.1 = b.2 ∧ 0 < b.1 then 1 else 0

/-- A missing physical bin follows by testing a nonnegative indicator;
no cancellation of signed rows is being used. -/
theorem no_diagonal {q : C22ProjectiveRoot} (h : CentralMirror q) :
    NoPositiveDiagonal q := by
  classical
  let P (T : Masks) := loss q (sites T) = 1 ∧
    (lineBin q T).1 = (lineBin q T).2 ∧ 0 < (lineBin q T).1
  have hz : lineSum q diagonalTest = 0 := by
    rw [mirror_exact h]
    decide
  have hd : (∑ T ∈ squareMasks 11, if P T then (1 : ℤ) else 0) = 0 := by
    refine Eq.trans ?_ hz
    rw [lineSum]
    refine Finset.sum_congr rfl ?_
    intro T _
    by_cases hl : loss q (sites T) = 1
    · simp [P,hl,diagonalTest]
    · simp [P,hl]
  rw [Finset.sum_boole] at hd
  have hzero : ((squareMasks 11).filter P).card = 0 := Int.ofNat_eq_zero.mp hd
  intro T ht hl i hi he
  have hh : T ∈ (squareMasks 11).filter P := by
    refine Finset.mem_filter.mpr ⟨ht,hl,?_,?_⟩
    · rw [he]
    · rw [he]; exact hi
  rw [Finset.card_eq_zero.mp hzero] at hh
  simp at hh

/-- With one dependency, deleting each selected tag preserves the
rank exactly when the unique smallest dependent set is everything. -/
theorem core_eq_iff {q : C22ProjectiveRoot} {E : Labels}
    (h : loss q E = 1) : core q E = E ↔ C22CentralRankNoColoop q E := by
  constructor
  · intro he i hi
    have hh : i ∈ core q E := by rw [he]; exact hi
    rw [core,Finset.mem_filter] at hh
    have hz := hh.2
    have hp := Finset.card_pos.mpr (show E.Nonempty from ⟨i,hi⟩)
    unfold loss at hz h
    rw [Finset.card_erase_of_mem hi] at hz
    omega
  · intro hn
    refine Finset.Subset.antisymm (core_subset q E) ?_
    intro i hi
    have hp := Finset.card_pos.mpr (show E.Nonempty from ⟨i,hi⟩)
    rw [core,Finset.mem_filter]
    refine ⟨hi,?_⟩
    rw [loss,Finset.card_erase_of_mem hi,hn i hi]
    unfold loss at h
    omega

theorem positive_of_cyclic {q : C22ProjectiveRoot} {E : Labels}
    (he : E.Nonempty) (hn : C22CentralRankNoColoop q E) :
    0 < loss q E := by
  obtain ⟨i,hi⟩ := he
  have hp := Finset.card_pos.mpr (show E.Nonempty from ⟨i,hi⟩)
  have hz := loss_nonneg q (E.erase i)
  rw [loss,Finset.card_erase_of_mem hi,hn i hi] at hz
  unfold loss
  omega

/-- A true central extension, not an unspecified square of the right
rank. The ordered orientation is U grows and V shrinks. -/
theorem extend_square {q : C22ProjectiveRoot} {p : Masks}
    (hm : p.1.card ≤ 11) (hn : 11 ≤ p.2.card) (hf : Fits p)
    (hl : 0 < loss q (sites p)) :
    ∃ T ∈ squareMasks 11, Below p T := by
  have hs : Slack p := by
    by_contra hx
    have h := edge_full q p (hm.trans hn) hf hx
    rw [loss_sites,h,sub_self] at hl
    exact (lt_irrefl _ hl)
  have hp : 0 < (faces 11 p).card := by
    have hshape : p ∈ shape p.1.card p.2.card := mem_shape.mpr ⟨rfl,rfl⟩
    rw [card_faces hshape hm hn]
    exact multiplicity_pos hm hn (by decide)
  obtain ⟨T,hT⟩ := Finset.card_pos.mp hp
  obtain ⟨ht,hbelow⟩ := mem_faces.mp hT
  obtain ⟨h₁,h₂⟩ := mem_shape.mp ht
  exact ⟨T,mem_squareMasks.mpr ⟨ht,fits_of_slack hbelow (h₁.trans h₂.symm) hs⟩,
    hbelow⟩

/-- Every smaller balanced cyclic fitting family would give a
positive equal-coordinate bin in a genuine central extension. -/
theorem widths_of_fitting {q : C22ProjectiveRoot} {p : Masks}
    (hc : CentralCap q) (hd : NoPositiveDiagonal q)
    (hb : p.1.card + p.2.card = 22) (hm : p.1.card ≤ 11)
    (hf : Fits p) (he : (sites p).Nonempty) (hn : C22CentralRankNoColoop q (sites p)) :
    p.1.card = 11 ∧ p.2.card = 11 := by
  have hl := positive_of_cyclic he hn
  obtain ⟨T,ht,hs⟩ := extend_square hm (by omega) hf hl
  have hsub := sites_subset.mpr hs
  have hle := loss_mono q hsub
  have hcap := hc T ht
  have h₁ : loss q (sites p) = 1 := by omega
  have h₂ : loss q (sites T) = 1 := by omega
  have hcore : core q (sites T) = sites p :=
    (core_inherited hsub hl h₂).symm.trans ((core_eq_iff h₁).mpr hn)
  have hmask : c22LabelResidualMaskEquiv (sites p) = p :=
    c22LabelResidualMaskEquiv.apply_symm_apply p
  have eq : lineBin q T = (11-p.1.card,11-p.1.card) := by
    change (11 - (c22LabelResidualMaskEquiv (core q (sites T))).1.card,
      (c22LabelResidualMaskEquiv (core q (sites T))).2.card - 11) = _
    rw [hcore,hmask,show p.2.card - 11 = 11 - p.1.card by omega]
  have hnot : ¬ 0 < 11-p.1.card := fun h => hd T ht h₂ _ h eq
  omega

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
