module

import Mathlib.Analysis.Complex.Polynomial.Basic
public import Cyc22EraseSegrePlane
public import Mathlib.Data.Fintype.EquivFin

public section

/- A simultaneous section for all ORIGINAL marked lines, at the
   very same q. No assertion that this section contains the entire
   interior or gives the required gross dimension. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane
open scoped BigOperators Classical

attribute [local irreducible] roster

/-- Perturbation of a single coefficient while fixing all other grid entries. -/
@[expose] def bump (c : G × G → ℂ) (i j : G) (t : ℂ) (v : G × G) : ℂ :=
  c v + if v = (i,j) then t else 0

theorem bumped (F : G → G → ℂ) (c : G × G → ℂ) (i j : G) (t : ℂ) :
    reference F (bump c i j t) = reference F c + t * F i j := by
  change (∑ v : G × G, (c v + if v = (i,j) then t else 0) * F v.1 v.2) =
    (∑ v : G × G, c v * F v.1 v.2) + t * F i j
  simp [add_mul,Finset.sum_add_distrib,ite_mul]

variable {q : ℂ}

theorem avoid_marks (M : ↥(roster q) → G → G → ℂ)
    (supported : ∀ k, ∃ i j, M k i j ≠ 0) (K : Finset ↥(roster q)) :
    ∃ c : G × G → ℂ, ∀ k ∈ K, reference (M k) c ≠ 0 := by
  induction K using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,by simp⟩
  | @insert k K _ ih =>
    obtain ⟨c,hc⟩ := ih
    by_cases e : reference (M k) c = 0
    · obtain ⟨i,j,nz⟩ := supported k
      let forbidden := fun l => -reference (M l) c / M l i j
      obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset (insert 0 (K.image forbidden))
      have nt : t ≠ 0 := fun h => ht (Finset.mem_insert.mpr (Or.inl h))
      refine ⟨bump c i j t,?_⟩
      intro l hl
      rw [bumped]
      rcases Finset.mem_insert.mp hl with eqn | member
      · rw [eqn,e,zero_add]
        exact mul_ne_zero nt nz
      intro bad
      by_cases z : M l i j = 0
      · exact hc l member (by simpa only [z,mul_zero,add_zero] using bad)
      have eqn : t = forbidden l := by
        apply (eq_div_iff z).mpr
        calc
          _ = reference (M l) c + t * M l i j - reference (M l) c := by ring
          _ = _ := by rw [bad,zero_sub]
      exact ht (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨l,member,eqn.symm⟩)))
    · refine ⟨c,?_⟩
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | member
      · exact e
      · exact hc l member

theorem exists_section (q : ℂ) : ∃ c : G × G → ℂ, (anchored c).visible q := by
  have pair (k : ↥(roster q)) : ∃ h w, Lines q k.val.1 k.val.2 h w :=
    ((member q k.val.1 k.val.2).mp k.property).2.2.2
  let h := fun k => Classical.choose (pair k)
  let w := fun k => Classical.choose (Classical.choose_spec (pair k))
  have line (k : ↥(roster q)) : Lines q k.val.1 k.val.2 (h k) (w k) :=
    Classical.choose_spec (Classical.choose_spec (pair k))
  let M := fun k => sheet q (h k) (w k)
  have supported (k : ↥(roster q)) : ∃ i j, M k i j ≠ 0 := by
    have ca := ((member q k.val.1 k.val.2).mp k.property).1
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < k.val.1.card by rw [ca]; decide)
    have card : Fintype.card G = 22 := ZMod.card 22
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < (k.val.1ᶜ).card by
      rw [Finset.card_compl,card,ca]; decide)
    exact ⟨i,j,mul_ne_zero (((line k).2.2.2 i).mpr hi) (((line k).1 j).mpr hj)⟩
  obtain ⟨c,good⟩ := avoid_marks (q := q) M supported Finset.univ
  exact ⟨c,fun k => ⟨h k,w k,line k,good k (Finset.mem_univ _)⟩⟩

/-- Anchored plane selected using existence of a reference section. -/
@[expose] noncomputable def chosen (q : ℂ) := anchored (Classical.choose (exists_section q))

theorem prepared (q : ℂ) : (chosen q).charged q ∧ (chosen q).visible q :=
  ⟨anchor_charge _ q,Classical.choose_spec (exists_section q)⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane
end
