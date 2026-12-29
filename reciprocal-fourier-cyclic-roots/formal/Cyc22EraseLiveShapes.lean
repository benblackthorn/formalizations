module

public import Cyc22EraseLivePivot
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Basic

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
open scoped BigOperators
open Split (layer)
open LiveTwo (rowKeys PivotRows)

/-- Reflection of the selected residues about one half. -/
@[expose] def mirror (M : Finset Key) : Finset Key :=
  Finset.univ.filter fun x : Key => 1-x ∈ M

/-- Remaining explicit alternatives for the four-residue set. -/
abbrev Other (M : Finset Key) : Prop :=
  M = {3,6,8,9} ∨ M = {3,7,9,10} ∨ M = {2,7,9,10} ∨
  M = {2,5,7,8} ∨ M = {3,4,7,10}

/-- Decision procedure for the other four-residue alternatives. -/
local instance decOther (S : Finset Key) : Decidable (Other S) := by
  unfold Other
  infer_instance

private abbrev Read (M : Finset Key) : Prop :=
  squares M + 2*keySum M^2 + 2*keySum M + 1 = 0 →
  M ≠ Plus → M ≠ Minus → Other M ∨ Other (mirror M)

private abbrev tailKeys : Finset Key := {4,5,6,7,8,9,10}

private theorem partition (M : Finset Key) (card : M.card = 4)
    (a : 0 ∉ M) (b : 1 ∉ M) : Read M := by
  have into : ∀ x : Key, x ≠ 0 → x ≠ 1 → x ≠ 2 → x ≠ 3 → x ∈ tailKeys := by decide
  by_cases c : 2 ∈ M
  · by_cases d : 3 ∈ M
    · have scan : ∀ T : ↥(tailKeys.powersetCard 2),
        Read (insert 2 (insert 3 T.val)) := by
        unfold Read
        decide +kernel
      have d' := Finset.mem_erase.mpr ⟨(by decide : (3 : Key) ≠ 2),d⟩
      have hit : (M.erase 2).erase 3 ∈ tailKeys.powersetCard 2 := by
        apply Finset.mem_powersetCard.mpr
        constructor
        · intro x hx
          obtain ⟨ne3,hx'⟩ := Finset.mem_erase.mp hx
          obtain ⟨ne2,sel⟩ := Finset.mem_erase.mp hx'
          exact into x (fun e => a (e ▸ sel)) (fun e => b (e ▸ sel)) ne2 ne3
        · rw [Finset.card_erase_of_mem d', Finset.card_erase_of_mem c,card]
      have out := scan ⟨_,hit⟩
      dsimp only at out
      rw [Finset.insert_erase d', Finset.insert_erase c] at out
      exact out
    · have scan : ∀ T : ↥(tailKeys.powersetCard 3),
        Read (insert 2 T.val) := by
        unfold Read
        decide +kernel
      have hit : M.erase 2 ∈ tailKeys.powersetCard 3 := by
        apply Finset.mem_powersetCard.mpr
        constructor
        · intro x hx
          obtain ⟨ne,sel⟩ := Finset.mem_erase.mp hx
          exact into x (fun e => a (e ▸ sel)) (fun e => b (e ▸ sel)) ne (fun e => d (e ▸ sel))
        · rw [Finset.card_erase_of_mem c,card]
      have out := scan ⟨_,hit⟩
      dsimp only at out
      rw [Finset.insert_erase c] at out
      exact out
  · by_cases d : 3 ∈ M
    · have scan : ∀ T : ↥(tailKeys.powersetCard 3),
        Read (insert 3 T.val) := by
        unfold Read
        decide +kernel
      have hit : M.erase 3 ∈ tailKeys.powersetCard 3 := by
        apply Finset.mem_powersetCard.mpr
        constructor
        · intro x hx
          obtain ⟨ne,sel⟩ := Finset.mem_erase.mp hx
          exact into x (fun e => a (e ▸ sel)) (fun e => b (e ▸ sel)) (fun e => c (e ▸ sel)) ne
        · rw [Finset.card_erase_of_mem d,card]
      have out := scan ⟨_,hit⟩
      dsimp only at out
      rw [Finset.insert_erase d] at out
      exact out
    · have scan : ∀ T : ↥(tailKeys.powersetCard 4),
        Read T.val := by
        unfold Read
        decide +kernel
      refine scan ⟨M,?_⟩
      refine Finset.mem_powersetCard.mpr ⟨?_,card⟩
      intro x hx
      exact into x (fun e => a (e ▸ hx)) (fun e => b (e ▸ hx))
        (fun e => c (e ▸ hx)) (fun e => d (e ▸ hx))

theorem five_shapes {q : ℂ} {X Y : Finset G} (hq : IsPrimitiveRoot q 22) (src : Live q X Y)
    (p : PivotRows X) (row : (layer X true).card = 5) (col : (layer Y true).card = 4) :
    Other (rowKeys X) ∨ Other (mirror (rowKeys X)) := by
  obtain ⟨size,a,b,hit⟩ := pivot_keys hq src p row col
  obtain ⟨plus,minus⟩ := no_quad hq src p
  exact partition _ size a b hit plus minus

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveFour
end
