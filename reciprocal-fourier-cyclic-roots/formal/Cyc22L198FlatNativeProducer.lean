module

public import Cyc22FlatExactRelation
public import Cyc22L198FlatSupportPair
public import Cyc22L198MaskAxes

public section

open scoped BigOperators Classical
noncomputable section
namespace RF.CyclicRootRoles.At22.Literal

open RF.FlatExact
open Cyc22.LengthInterface (Live freqZeros)
open Cyc22.LengthInterface.Erasure.Moving (fwd dual)
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags

/-- The original coordinate and positive Fourier forms, now bundled. -/
def flatForm (m : Mark) : Module.Dual ℂ Vec :=
  ∑ i : G, coefficient m i • LinearMap.proj i

theorem flatForm_apply (m : Mark) (x : Vec) : flatForm m x = form m x := by
  simp only [flatForm, form, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]

/-- Tagged marks selected by the flat mask. -/
abbrev flatLabels (r : Mask) : Finset Mark :=
  Finset.univ.filter (selected r)

theorem mem_flatLabels (r : Mask) (m : Mark) :
    m ∈ flatLabels r ↔ selected r m := by simp

private theorem flatForm_single (m : Mark) (i : G) :
    flatForm m (Pi.single i 1) = coefficient m i := by
  rw [flatForm_apply, form, Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    simp [ne]
  · simp

/-- A flat expressed on its original native labels supplies both
    exact vectors; the support-pair constructor then produces the
    same-root live receipt, with no count or supplied circuit axes. -/
theorem live_of_balanced_connected_label_span (r : Mask) (pr : proper r)
    (bal : r.1.card = r.2.card)
    (gain : ∀ m, m ∉ flatLabels r → Module.finrank ℂ (incidentSpan flatForm (flatLabels r)) <
      Module.finrank ℂ (incidentSpan flatForm (insert m (flatLabels r))))
    (connected : ¬ ∃ A B : Finset Mark, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
      A ∪ B = flatLabels r ∧ Module.finrank ℂ (incidentSpan flatForm (flatLabels r)) =
        Module.finrank ℂ (incidentSpan flatForm A) + Module.finrank ℂ (incidentSpan flatForm B)) :
    Live zeta r.1 (freqZeros r.2) := by
  have L : r.1.Nonempty := by
    obtain ⟨m,hm⟩ := pr.1
    cases m with
    | inl i => exact ⟨i,hm⟩
    | inr j =>
        apply Finset.card_pos.mp
        rw [bal]
        exact Finset.card_pos.mpr ⟨j,hm⟩
  have R : r.2.Nonempty := by
    apply Finset.card_pos.mp
    rw [← bal]
    exact Finset.card_pos.mpr L
  obtain ⟨i,hi⟩ := L
  obtain ⟨j,hj⟩ := R
  have two : 2 ≤ (flatLabels r).card := by
    have sub : ({Sum.inl i,Sum.inr j} : Finset Mark) ⊆ flatLabels r := by
      intro e he
      rcases Finset.mem_insert.mp he with same|last
      · subst e
        exact (mem_flatLabels r _).mpr hi
      · have e' := Finset.mem_singleton.mp last
        subst e
        exact (mem_flatLabels r _).mpr hj
    simpa using Finset.card_le_card sub
  have outside : ∃ m, m ∉ flatLabels r := by
    obtain ⟨m,hm⟩ := pr.2
    exact ⟨m,fun e => hm ((mem_flatLabels r m).mp e)⟩
  obtain ⟨x,nx,hx⟩ := exists_exact_zero_of_rank_gain flatForm (flatLabels r) gain outside
  obtain ⟨a,rel,ha⟩ := exists_exact_relation_of_connected flatForm (flatLabels r) two connected
  let u : G → ℂ := rightPart a
  have nu : u ≠ 0 := fun z =>
    (ha (.inr j)).mpr ((mem_flatLabels r _).mpr hj) (congrFun z j)
  have row (k : G) : a (.inl k) + fwd zeta u k = 0 := by
    have ev := congrArg (fun f : Module.Dual ℂ Vec => f (Pi.single k 1)) rel
    simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
      flatForm_single,LinearMap.zero_apply] at ev
    exact (expand a k).symm.trans ev
  have same : opposite zeta u = a := by
    funext m
    cases m with
    | inl k =>
        change -dual zeta u k = a (.inl k)
        rw [transposed]
        calc
          _ = (a (.inl k) + fwd zeta u k) - fwd zeta u k := by rw [row,zero_sub]
          _ = _ := add_sub_cancel_right _ _
    | inr k => rfl
  apply live_from_exact_pair bal nx nu
  · intro k
    have eq := (hx (.inl k)).trans (mem_flatLabels r (.inl k))
    simpa only [flatForm_apply,time_form,primal,selected] using eq
  · intro k
    have eq := (hx (.inr k)).trans (mem_flatLabels r (.inr k))
    simpa only [flatForm_apply,freq_form,primal,selected,F] using eq
  · intro k
    rw [same]
    exact (ha (.inl k)).trans (mem_flatLabels r (.inl k))
  · intro k
    rw [same]
    exact (ha (.inr k)).trans (mem_flatLabels r (.inr k))

end RF.CyclicRootRoles.At22.Literal
end
