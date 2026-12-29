module

public import Cyc22PaleyBandSevenReverse
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

/-- The restriction to reverse squares is imposed at both ends of the
same face relation; no symmetry factor is used. -/
@[expose] def backwards (q : C22ProjectiveRoot) :=
  (byColumn q).filter fun T => ¬ BandVisit T

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenField.FourRow
  renaming branch → fours

/-- Seven-by-eight children satisfying the lower condition from the base. -/
@[expose] def parents (q : C22ProjectiveRoot) (T : Masks) :=
  (children 7 8 T).filter (Below (base q T))

theorem reverse_link {q : C22ProjectiveRoot} {T p : Masks} :
    (T ∈ backwards q ∧ p ∈ parents q T) ↔ (T ∈ faces 7 p ∧ p ∈ fours q) := by
  have link := linked (q := q) (p := p) (T := T) (le_refl 7) (by decide : 7 ≤ 8)
  constructor
  · rintro ⟨ht,hp⟩
    obtain ⟨hc,hr⟩ := Finset.mem_filter.mp ht
    obtain ⟨hf,hg⟩ := link.mp ⟨(Finset.mem_filter.mp hc).1,hp⟩
    refine ⟨hf,Finset.mem_filter.mpr ⟨hg,?_⟩⟩
    rw [common_rows hg hf]
    exact (column_reverse hc).mp hr
  · rintro ⟨hf,hp⟩
    obtain ⟨hg,hu⟩ := Finset.mem_filter.mp hp
    have hc := column_iff.mpr ⟨p,hg,hf⟩
    rw [common_rows hg hf] at hu
    refine ⟨Finset.mem_filter.mpr ⟨hc,(column_reverse hc).mpr hu⟩,?_⟩
    exact (link.mpr ⟨hf,hg⟩).2

theorem one_parent {q : C22ProjectiveRoot} {T : Masks} (ht : T ∈ backwards q) :
    (parents q T).card = 1 := by
  obtain ⟨hc,hr⟩ := Finset.mem_filter.mp ht
  have he := reverse_height hc hr
  have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).1
  have hv := (mem_shape.mp hs).2
  have ha := Finset.card_sdiff_add_card_eq_card (base_below q T).2
  have hg : (base q T).2.card = 8 := by omega
  rw [parents,interval_card (le_refl 7) (by decide : 7 ≤ 8) hs (base_below q T)]
  simp only [ways,Nat.sub_self,Nat.choose_zero_right,one_mul,hg]; decide

theorem backwards_count (q : C22ProjectiveRoot) : (backwards q).card = 96800 := by
  calc
    _ = ∑ _T ∈ backwards q, (1 : ℕ) := by simp
    _ = ∑ T ∈ backwards q, ∑ _p ∈ parents q T, (1 : ℕ) := by
      refine Finset.sum_congr rfl fun T ht => ?_
      rw [Finset.sum_const,one_parent ht,one_smul]
    _ = ∑ p ∈ fours q, ∑ _T ∈ faces 7 p, (1 : ℕ) := by
      refine Finset.sum_comm' (s := backwards q) (t := parents q)
        (t' := fours q) (s' := faces 7) (f := fun _T _p => (1 : ℕ)) ?_
      exact fun _ _ => reverse_link
    _ = ∑ _p ∈ fours q, (8 : ℕ) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
      rw [Finset.sum_const,card_faces hs (le_refl 7) (by decide : 7 ≤ 8)]; decide
    _ = _ := by
      rw [Finset.sum_const,fours,SevenField.FourRow.majority_four_count]; decide

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
