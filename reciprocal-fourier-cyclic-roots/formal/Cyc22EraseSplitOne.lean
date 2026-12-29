module

public import Cyc22EraseSplitSharedRows

public section

/- Compute the disjoint four exclusive minority keys from the
   labelled layer itself. Neither overlap nor a fifth key is
   inferred from a numerical rank charge. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
open scoped BigOperators Classical
open Dyad

variable {q : ℂ} {A V : Finset G}

theorem no_shared (hq : IsPrimitiveRoot q 22) (defect : 2 ≤ dim q A V)
    (cv : V.card = 11) (cw : (Aᶜ).card = 11) (once : (shared A).card = 1)
    (b d : Bool) (short : (layer V b).card = 3) (freq : (layer Aᶜ d).card = 5) :
    False := by
  have pair := other_bit V b
  have holes : ((layer V (!b))ᶜ).card = 3 := by
    rw [Finset.card_compl,Fintype.card_fin]
    have eight : (layer V (!b)).card = 8 := by linarith only [pair,short,cv]
    rw [eight]
  obtain ⟨h,hmem⟩ := Finset.card_pos.mp (show 0 < (shared A).card by rw [once]; decide)
  have hh : shared A = {h} := by
    have e := Finset.card_erase_add_one hmem
    have erase : (shared A).erase h = ∅ := Finset.card_eq_zero.mp (by linarith only [e,once])
    exact (Finset.insert_erase hmem).symm.trans (by rw [erase]; rfl)
  have part := partition A
  obtain ⟨k,miss⟩ := Finset.card_pos.mp (show 0 < (vacant A).card by linarith only [part,cw,once])
  have denied : k ∉ layer Aᶜ d := by
    have mem : k ∈ layer A d := by
      cases d
      · exact (Finset.mem_inter.mp miss).1
      · exact (Finset.mem_inter.mp miss).2
    intro bad
    exact Finset.mem_compl.mp ((in_layer _ _ _).mp bad) ((in_layer _ _ _).mp mem)
  have hit : h ∈ layer Aᶜ d := same_bit d h hmem
  let N := (layer Aᶜ d).erase h
  have n₄ : N.card = 4 := by
    have e := Finset.card_erase_add_one hit
    unfold N
    linarith only [e,freq]
  let hf : F := h
  let kf : F := k
  let a : F → F := fun j => j-hf
  let m : F := kf-hf
  have inj : Function.Injective a := by
    intro i j e
    calc
      i = a i + hf := by unfold a; ring
      _ = j := by rw [e]; unfold a; ring
  have kh : k ≠ h := by intro e; apply denied; rw [e]; exact hit
  have nz : m ≠ 0 := sub_ne_zero.mpr (show kf ≠ hf from kh)
  have away : ∀ j ∈ N, a j ≠ 0 ∧ a j ≠ m := by
    intro j hj
    obtain ⟨ne,in_d⟩ := Finset.mem_erase.mp hj
    have out : (j : Key) ≠ k := by intro e; apply denied; rw [← e]; exact in_d
    exact ⟨sub_ne_zero.mpr (show (show F from j) ≠ hf from ne),
      fun e => out (inj (show a j = a k from e))⟩
  refine shared_rows hq short holes n₄ inj nz away ?_
  intro s hs t ht y hy z hz
  by_cases eqn : s = t
  · subst t; ring
  obtain ⟨p⟩ := probe hq defect cv once.le short hs ht eqn
  exact p.cancel hq miss d h hh y z (Finset.mem_compl.mp hy) (Finset.mem_compl.mp hz)

theorem no_triple (hq : IsPrimitiveRoot q 22) (defect : 2 ≤ dim q A V)
    (cv : V.card = 11) (cw : (Aᶜ).card = 11) (limit : (paired Aᶜ).card ≤ 1)
    (b d : Bool) (short : (layer V b).card = 3) (freq : (layer Aᶜ d).card = 5) :
    False := by
  by_cases z : (paired Aᶜ).card = 0
  · exact no_disjoint hq defect cv z b d short freq
  have one : (paired Aᶜ).card = 1 := by exact Nat.le_antisymm limit (Nat.pos_of_ne_zero z)
  exact no_shared hq defect cv cw one b d short freq

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
end
