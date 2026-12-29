module

public import Cyc22SevenChannelLoss
public import Cyc22SevenFitInsert
public import Cyc22SevenCover

/-!
# Conditional same-mask deletion for the two normalized signed survivors

The proof does not take a parent, parent rank, tenth-column witness or new loss as input.
The supplied row relation, row labels, normalized columns and colour hypothesis are explicit.
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- The restored original column yields a positive parent on exactly the same U.
The first projection excludes this case from the residual outside EightField.deleted. -/
theorem signed_child_deleted (q : C22ProjectiveRoot) (U V : Shore)
    (hchild : (U,V) ∈ positiveSites q 8 9) (M : Finset F) (hM : M.card = 7)
    (row : F → Fin 22) (j : Fin 22) (α : Fin 2)
    (hopp : α.val + (c22ActualSiteParity j).val = 1)
    (hrow : ∀ x ∈ M, c22ActualSiteParity (row x) = α ∧ c22ActualSiteResidue (row x) = x)
    (hm : ∀ x ∈ M, row x ∈ U) (hj : j ∈ U)
    (A : F → ℂ) (B η : ℂ) (hnt : B ≠ 0 ∨ ∃ x ∈ M, A x ≠ 0)
    (col : F → Fin 22) (z d : F) (hd : d ≠ 0)
    (hcol : ∀ r : F, r ≠ 1 → r ≠ -1 → c22ActualSiteResidue (col r) = z+d*r)
    (hin : ∀ r : F, r ≠ 1 → r ≠ -1 → col r ∈ V)
    (E : Finset F) (hE : E = plus ∨ E = minus)
    (hc : ∀ r : F, r ≠ 1 → r ≠ -1 →
      η * (-1 : ℂ) ^ (c22ActualSiteParity (col r)).val = colourSign E r)
    (hdep : ∀ r : F, r ≠ 1 → r ≠ -1 → entrySum q M row j A B (col r) = 0) :
    (U,V) ∈ EightField.deleted ∧ B ≠ 0 ∧ RowPattern M (c22ActualSiteResidue j) A ∧
      ∃ c : Fin 22, c ∉ V ∧
        ((E = plus ∧ c22ActualSiteResidue c = z-d) ∨
         (E = minus ∧ c22ActualSiteResidue c = z+d)) ∧
        η * (-1 : ℂ) ^ (c22ActualSiteParity c).val = -1 ∧
        (∀ w ∈ insert c V, entrySum q M row j A B w = 0) ∧
        (U,insert c V) ∈ positiveSites q 8 10 := by
  obtain ⟨hb, hpat, hres⟩ :=
    signed_parent_column q M hM row j α hopp hrow A B η hnt col z d hd hcol E hE hc hdep
  have hex : ∃ k : F, ((E = plus ∧ k = z-d) ∨ (E = minus ∧ k = z+d)) ∧
      Restores q M row j A B η col k := by
    rcases hres with ⟨he, hs⟩ | ⟨he, hs⟩
    · exact ⟨z-d, .inl ⟨he, rfl⟩, hs⟩
    · exact ⟨z+d, .inr ⟨he, rfl⟩, hs⟩
  obtain ⟨k, he, hs⟩ := hex
  have hv : V.card = 9 := by
    rw [positiveSites, Finset.mem_filter] at hchild
    exact (mem_shape.mp hchild.1).2
  have hcover := nine_cover V hv col z d hd hcol hin
  obtain ⟨c, hnew, hk, hsign, hall⟩ := restored_mask q V M row j A B η col k hs hcover hdep
  have hl := positive_on q U (insert c V) M row j α hopp hrow hm hj A B hb hall
  obtain ⟨hdeleted, hparent⟩ := insert_deleted q U V hchild c hnew hl
  exact ⟨hdeleted, hb, hpat, c, hnew, by rw [hk]; exact he, hsign, hall, hparent⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
