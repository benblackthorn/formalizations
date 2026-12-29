module

public import Cyc22EraseFlagsAddress

public section

/- The four rank-neighbour statements for the literal ordered block.
   No equality with a census predicate is used. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open scoped BigOperators Classical

variable {q : ℂ} {A V : Finset G} {x : G → ℂ}

/-- Rank preservation under single deletions and rank increase under single additions. -/
@[expose] def Moves (q : ℂ) (A V : Finset G) : Prop :=
  (∀ i ∈ A, (subFourier q (A.erase i) V).rank = (subFourier q A V).rank) ∧
  (∀ i ∈ V, (subFourier q A (V.erase i)).rank = (subFourier q A V).rank) ∧
  (∀ i, i ∉ A → (subFourier q (insert i A) V).rank = (subFourier q A V).rank + 1) ∧
  (∀ i, i ∉ V → (subFourier q A (insert i V)).rank = (subFourier q A V).rank + 1)

theorem erase_row (i : G) (forced : ∀ z, z ∈ K q (A.erase i) V → fwd q z i = 0) :
    (subFourier q (A.erase i) V).rank = (subFourier q A V).rank := by
  have eqn : K q (A.erase i) V = K q A V := by
    apply le_antisymm
    · intro z hz
      refine ⟨hz.1,?_⟩
      intro j hj
      by_cases same : j = i
      · subst j; exact forced z hz
      · exact hz.2 j (Finset.mem_erase.mpr ⟨same,hj⟩)
    · intro z hz
      exact ⟨hz.1,fun j hj => hz.2 j (Finset.mem_erase.mp hj).2⟩
  have en : dim q (A.erase i) V = dim q A V := by unfold dim; rw [eqn]
  have d := read_rank q A V
  have d' := read_rank q (A.erase i) V
  rw [en] at d'
  exact Nat.add_right_cancel (d'.trans d.symm)

theorem insert_column (i : G) (hi : i ∉ V)
    (forced : ∀ z, z ∈ K q A (insert i V) → z i = 0) :
    (subFourier q A (insert i V)).rank = (subFourier q A V).rank + 1 := by
  have eqn : K q A (insert i V) = K q A V := by
    apply le_antisymm
    · intro z hz
      refine ⟨?_,hz.2⟩
      intro j hj
      by_cases same : j = i
      · subst j; exact forced z hz
      · exact hz.1 j (fun h => hj ((Finset.mem_insert.mp h).resolve_left same))
    · intro z hz
      exact ⟨fun j hj => hz.1 j (fun h => hj (Finset.mem_insert.mpr (Or.inr h))),hz.2⟩
  have en : dim q A (insert i V) = dim q A V := by unfold dim; rw [eqn]
  have d := read_rank q A V
  have d' := read_rank q A (insert i V)
  have count := Finset.card_insert_of_notMem hi
  rw [en,count,← d,Nat.add_right_comm _ _ 1] at d'
  exact Nat.add_right_cancel d'

theorem all_moves (hq : IsPrimitiveRoot q 22) (law : Law (primal q) x) :
    Moves q (timeZeros (primal q x)) (cols q x) := by
  have mem := witness hq x
  refine ⟨fun i hi => erase_row i (no_time hq law i hi),?_,?_,
    fun i hi => insert_column i hi (no_frequency hq law i hi)⟩
  · intro i hi
    exact erase_column i hi mem ((full q x i).mp hi)
  · intro i hi
    apply insert_row i mem
    rw [wave_inverse hq]
    exact fun e => hi ((row_yes q x i).mpr e)

theorem strict (hq : IsPrimitiveRoot q 22) (x : G → ℂ) (L : G) (nz : x L ≠ 0) :
    (subFourier q (timeZeros (primal q x)) (cols q x)).rank < (cols q x).card := by
  have z : fwd q (reflected q x) L ≠ 0 := by rw [wave_inverse hq]; exact nz
  have r := insert_row L (witness hq x) z
  have rNew := read_rank q (insert L (timeZeros (primal q x))) (cols q x)
  rw [r] at rNew
  exact Nat.lt_of_succ_le ((Nat.le_add_right _ _).trans rNew.le)

theorem at_boundary {k : ↥(roster q)} {h w : G → ℂ} {c : Choice q k h w}
    (hq : IsPrimitiveRoot q 22) (p : special c →ₐ[ℂ] ℂ)
    (hr : p (specialize (base c) (radial c)) = 0) :
    Moves q (timeZeros (primal q (primalAt p))) (cols q (primalAt p)) ∧
    (subFourier q (timeZeros (primal q (primalAt p))) (cols q (primalAt p))).rank <
      (cols q (primalAt p)).card ∧
    freqZeros (cols q (primalAt p)) = frequencyZeros (primal q (primalAt p)) := by
  obtain ⟨law,_,_,nz,_⟩ := boundary p hr
  exact ⟨all_moves hq law,strict hq _ c.L nz,frequency_back q _⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
end
