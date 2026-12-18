module

public import ConductorDescent.Statements.NineteenAgreements
import ConductorDescent.Support.Nineteen.SignTypes
import ConductorDescent.Support.Nineteen.RepeatedBounds
import ConductorDescent.Support.Nineteen.LagPartitions
import ConductorDescent.Support.Nineteen.AgreementFloor
import ConductorDescent.SmallNorm.Labels
import ConductorDescent.Support.Cycles.PowerCap

/-!
# At most nine ratio labels and at least thirteen fifth-power agreements force eight pentagons
-/

public section

namespace ConductorDescent.Statements

open Order19

open Boundary ConductorDescent.Interval Finset

private theorem enough_agreements : ∀ M ∈ fortyParts, (∀ q ∈ M, q ∣ 35 ∨ q ≤ 9) →
    13 ≤ M.length + 4 * M.count 5 → M = [5,5,5,5,5,5,5,5] := by decide +kernel

private theorem short_ratio_parts {k : ℕ} (hk : 0 < k) {A B : Row}
    (few : (ratioLabels A B).encard ≤ 9) {t : Time} {L : List CycleData}
    (h : Decomposes k (rowBag (correctedList A B t)) L) :
    ∀ q ∈ L.map Prod.fst, q ∣ 35 ∨ q ≤ 9 := by
  intro q hq
  by_cases e : q ∣ 35
  · exact Or.inl e
  right
  obtain ⟨qp,_,a,ha,sub⟩ := h.packing.part hq
  have incl : (powerImage 35 (cycleBag q a) : Set ℂ) ⊆ ratioLabels A B := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hz)
    exact ⟨t,x,Multiset.mem_of_le sub hx,rfl⟩
  have small := (Set.encard_le_encard incl).trans few
  rw [Set.encard_coe_eq_coe_finsetCard,SmallNorm.labels_exact hk ha qp
    (qp.coprime_iff_not_dvd.mpr e)] at small
  exact_mod_cast small

/-- With the vanishing first row and three equal pentagons in the companion,
each nonidentity lag of a pair must split into eight pentagons. At most eight
seventh-power agreements per lag give at most 144 in total, short of 162. -/
theorem agreement_ceiling_at_nineteen :
  ∀ k : ℕ, Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    VanishingRow k A → ∀ S, DifferenceTriple S → ∀ a ∈ roots k, ThreePentagons S B a a a →
      (∀ t : Time, t ≠ 1 → SplitsIntoCycles 8 5 (correctedList A B t) ∧
        (∀ L, Decomposes k (rowBag (correctedList A B t)) L →
          (L.map Prod.fst).Perm [5,5,5,5,5,5,5,5]) ∧
        correctedAgreements A B t ≤ 8) ∧
      totalAgreements A B ≤ 18 * 8 ∧ 162 ≤ totalAgreements A B := by
  intro k ho least A B pair van S hs a ha eq
  have low := (agreement_floor_at_nineteen k ho least A B pair.1 pair.2.1 van S hs a ha
    eq).2.2.2
  obtain ⟨_,many,_,_,few⟩ := repeated_block_bounds_at_nineteen.2 k ho least A B pair.1
    pair.2.1 van S hs a ha eq
  have force (t : Time) (ht : t ≠ 1) L (h : Decomposes k (rowBag (correctedList A B t)) L) :
      (L.map Prod.fst).Perm [5,5,5,5,5,5,5,5] := by
    obtain ⟨M,hM,p⟩ := (corrected_partitions_at_nineteen k ho least A B pair).2 t ht L h
    have cap := (show 13 ≤ powerCount 5 1 _ from many t).trans
      (h.packing.power_cap ho.pos.ne' (by decide) 1)
    rw [p.length_eq,p.count_eq 5] at cap
    have eq := enough_agreements M hM
      (fun q hq => short_ratio_parts ho.pos few h q (p.mem_iff.mpr hq)) cap
    rwa [eq] at p
  obtain ⟨R,_,parts,_⟩ := (corrected_partitions_at_nineteen k ho least A B pair).1
  have bound (t : Time) (ht : t ≠ 1) : correctedAgreements A B t ≤ 8 := by
    have p := force t ht _ (parts t ht)
    have cap := (parts t ht).packing.power_cap ho.pos.ne' (by decide : Nat.Prime 7) 1
    rw [p.length_eq,p.count_eq 7] at cap
    change powerCount 7 1 _ ≤ 8
    exact cap.trans (by decide)
  refine ⟨fun t ht => ⟨?_,force t ht,bound t ht⟩,?_,low⟩
  · apply (parts t ht).packing.realize ho.pos.ne' (by decide)
    · intro q hq
      simpa using (force t ht _ (parts t ht)).mem_iff.mp hq
    rw [Fintype.card_sum,Fintype.card_option,size_time]
  unfold totalAgreements
  calc
    _ ≤ ∑ _t ∈ univ.erase (1 : Time), 8 := sum_le_sum fun t ht => bound t (mem_erase.mp ht).1
    _ = _ := by rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,size_time,smul_eq_mul]

theorem agreement_ceiling_at_nineteen_statement : AgreementCeilingAtNineteen :=
  agreement_ceiling_at_nineteen

end ConductorDescent.Statements
