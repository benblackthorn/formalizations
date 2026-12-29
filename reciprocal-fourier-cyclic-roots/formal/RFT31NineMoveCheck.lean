module

import RFT31NineParameters
public import RFT31NineReaderDefinitions
public import RFT31NineCircleMoves

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

/-- Coordinatewise equality test on both words of length 26. -/
noncomputable abbrev pairTest (x y : Pair) : Bool :=
  allUntil (fun j => decide (x false j = y false j) && decide (x true j = y true j)) 26

theorem pairTest_sound (x y : Pair) (h : pairTest x y = true) : x = y := by
  funext b j
  have hv := each_of_all (fun n => decide (x false n = y false n) &&
    decide (x true n = y true n)) 26 h j.val j.val_lt
  rw [ZMod.natCast_zmod_val] at hv
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp hv
  cases b
  · exact of_decide_eq_true h₁
  · exact of_decide_eq_true h₂

namespace Circle

/-- One of the first three letters is coprime to nine. -/
abbrev seenUnit (w : Word) : Prop :=
  (w 0).val.Coprime 9 ∨ (w 1).val.Coprime 9 ∨ (w 2).val.Coprime 9

theorem primitive_of_seen (w : Word) (h : seenUnit w) : Primitive w := by
  rcases h with h | h | h
  · exact ⟨0, (invertible_iff _).mpr h⟩
  · exact ⟨1, (invertible_iff _).mpr h⟩
  · exact ⟨2, (invertible_iff _).mpr h⟩

/-- Test the move, primitive letters and match with the assigned representative. -/
noncomputable abbrev check (p : Fin 29) (u : Fin 6) : Bool :=
  let g := move p u
  decide (g.time.val.Coprime 26 ∧ g.phase.val.Coprime 9 ∧
      seenUnit (specialization p u false) ∧ seenUnit (specialization p u true)) &&
    pairTest (act g (specialization p u)) (key (circleIndex p u))

theorem sound (p : Fin 29) (u : Fin 6) (h : check p u = true) :
    (Valid (move p u) ∧ act (move p u) (specialization p u) = key (circleIndex p u)) ∧
      ∀ b, Primitive (specialization p u b) := by
  let g := move p u
  change (decide (g.time.val.Coprime 26 ∧ g.phase.val.Coprime 9 ∧
      seenUnit (specialization p u false) ∧ seenUnit (specialization p u true)) &&
    pairTest (act g (specialization p u)) (key (circleIndex p u))) = true at h
  obtain ⟨hu, he⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨ht, hs, ha, hb⟩ := of_decide_eq_true hu
  refine ⟨⟨⟨(invertible_iff g.time).mpr ht, (invertible_iff g.phase).mpr hs⟩,
    pairTest_sound _ _ he⟩, ?_⟩
  intro b
  cases b
  · exact primitive_of_seen _ ha
  · exact primitive_of_seen _ hb

end Circle

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
