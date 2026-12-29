module

public import Cyc22L198ArchivedStatement
public import Cyc22L198OriginalAddress
public import Cyc22L198FlatNativeForward

public section

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.Literal

open scoped BigOperators Classical
open RF.FlatExact (incidentSpan form_mem)
open Cyc22.LengthInterface (roster)
open RFPalomar.Boundary (cyclicArrangement balancedFlats)

noncomputable section

private abbrev archiveC22 := cyclicArrangement 22

private theorem native_mark_same (m : OriginalMark) : originalMark m = m := by
  cases m <;> rfl

private theorem flatLabels_original (S : Finset OriginalMark) :
    flatLabels (originalMask S) = S := by
  ext m
  rw [mem_flatLabels]
  have eq := original_selected S m
  erw [native_mark_same m] at eq
  exact eq

theorem archived_form (m : OriginalMark) :
    (cyclicArrangement 22).form m = flatForm m := by
  apply LinearMap.ext
  intro x
  erw [flatForm_apply]
  cases m with
  | inl i =>
    change x i = form (.inl i) x
    exact (time_form i x).symm
  | inr j =>
    change (∑ a : Fin 22, (zeta ^ (j.val * a.val)) • LinearMap.proj a) x =
      ∑ a : Fin 22, (zeta ^ (j.val * a.val)) * x a
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]

/-- The same indexed span, including for insertions and both parts of a partition. -/
theorem archived_incident_rank (S : Finset OriginalMark) :
    (cyclicArrangement 22).centralRank S = Module.finrank ℂ (incidentSpan flatForm S) := by
  change Module.finrank ℂ (incidentSpan archiveC22.form S) = _
  rw [show archiveC22.form = flatForm from funext archived_form]
  rfl

private theorem archived_total_rank :
    archiveC22.centralRank (Finset.univ : Finset OriginalMark) = Fintype.card (Fin 22) := by
  rw [archived_incident_rank]
  let W := incidentSpan flatForm (Finset.univ : Finset Mark)
  change Module.finrank ℂ W = _
  have ann : W.dualCoannihilator = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    change x = 0
    funext i
    have hit : flatForm (.inl i) ∈ W := form_mem flatForm (Finset.mem_univ _)
    have ev := (Submodule.mem_dualCoannihilator x).mp hx _ hit
    simpa only [flatForm_apply, time_form, Pi.zero_apply] using! ev
  have dimension := Subspace.finrank_add_finrank_dualCoannihilator_eq W
  rw [ann, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card] at dimension
  exact dimension

private theorem archived_weight_balance (S : Finset OriginalMark) :
    (∑ m ∈ S, archiveC22.weight m) = 0 ↔
      (originalMask S).1.card = (originalMask S).2.card := by
  let r := originalMask S
  have pack : r.1.disjSum r.2 = S := by
    refine Eq.trans ?_ (flatLabels_original S)
    change r.1.disjSum r.2 = flatLabels r
    ext m
    cases m with
    | inl i => exact Finset.inl_mem_disjSum.trans (mem_flatLabels r (.inl i)).symm
    | inr j => exact Finset.inr_mem_disjSum.trans (mem_flatLabels r (.inr j)).symm
  have weights : (∑ m ∈ S, archiveC22.weight m) = -(r.1.card : ℂ) + (r.2.card : ℂ) := by
    calc
      _ = ∑ m ∈ r.1.disjSum r.2, archiveC22.weight m := by rw [pack]; rfl
      _ = _ := by
        erw [Finset.sum_disjSum]
        change (∑ _m ∈ r.1, (-1 : ℂ)) + (∑ _m ∈ r.2, (1 : ℂ)) = _
        simp
  change (∑ m ∈ S, archiveC22.weight m) = 0 ↔ r.1.card = r.2.card
  rw [weights, add_comm, ← sub_eq_add_neg, sub_eq_zero]
  exact ⟨fun h => Nat.cast_injective h.symm,
    fun h => congrArg (fun n : ℕ => (n : ℂ)) h.symm⟩

attribute [local irreducible] labels roster balancedFlats

/-- Pointwise, at the identical original labelled subset, not a count comparison. -/
theorem archived_flat_readback (S : Finset OriginalMark) :
    S ∈ (cyclicArrangement 22).balancedFlats ↔ originalMask S ∈ labels := by
  simp only [balancedFlats, labels, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, balance⟩
    have pr : proper (originalMask S) := by
      constructor
      · obtain ⟨m, hm⟩ := f.1
        exact ⟨originalMark m, (original_selected S m).mpr hm⟩
      · by_cases missing : ∃ m, ¬selected (originalMask S) m
        · exact missing
        · exfalso
          have full : S = Finset.univ := Finset.eq_univ_of_forall fun m => by
            apply (original_selected S m).mp
            by_contra absent
            exact missing ⟨originalMark m, absent⟩
          have rank := f.2.2.1
          rw [full, archived_total_rank] at rank
          exact (Nat.lt_irrefl _) rank
    have gain : ∀ m, m ∉ flatLabels (originalMask S) →
        Module.finrank ℂ (incidentSpan flatForm (flatLabels (originalMask S))) <
        Module.finrank ℂ (incidentSpan flatForm (insert m (flatLabels (originalMask S)))) := by
      erw [flatLabels_original S]
      simpa only [archived_incident_rank] using! f.2.1
    have conn : ¬ ∃ T U : Finset Mark, T.Nonempty ∧ U.Nonempty ∧ Disjoint T U ∧
        T ∪ U = flatLabels (originalMask S) ∧
        Module.finrank ℂ (incidentSpan flatForm (flatLabels (originalMask S))) =
          Module.finrank ℂ (incidentSpan flatForm T) +
            Module.finrank ℂ (incidentSpan flatForm U) := by
      erw [flatLabels_original S]
      simpa only [archived_incident_rank] using! f.2.2.2
    have c := of_live (live_of_balanced_connected_label_span (originalMask S) pr
      ((archived_weight_balance S).mp balance) gain conn)
    change circuitPoint (address (address (originalMask S))) at c
    simpa only [reverse_address] using! c
  · intro c
    obtain ⟨n, gain, rank, conn⟩ := flat_rank_of_circuitPoint c
    erw [flatLabels_original S] at gain conn rank
    refine ⟨⟨?_, ?_, ?_, ?_⟩, (archived_weight_balance S).mpr c.2.1⟩
    · simpa only [flatLabels_original] using! n
    · simpa only [archived_incident_rank] using! gain
    · apply Nat.lt_of_succ_le
      apply le_of_eq
      simpa only [archived_incident_rank,
        Module.finrank_fintype_fun_eq_card] using! rank
    · simpa only [archived_incident_rank] using! conn

/-- There is no surviving multiplicity from exchange, reflection or affine orbits. -/
def archivedBalancedRoster : ↥((cyclicArrangement 22).balancedFlats) ≃ ↥(roster zeta) :=
  originalRosterEquiv _ archived_flat_readback

end
end RF.CyclicRootRoles.At22.Literal

namespace RF.CyclicRootRoles.At22.Literal

open scoped BigOperators Classical
open RFPalomar.Boundary (cyclicArrangement balancedFlats)

noncomputable section

attribute [local irreducible] labels balancedFlats

end
end RF.CyclicRootRoles.At22.Literal
