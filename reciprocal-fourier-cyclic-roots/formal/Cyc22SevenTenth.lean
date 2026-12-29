module

public import Cyc22SevenParent
public import Cyc22SevenColours

/-!
# Restore the exact minority column on the unreflected physical child
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- One new physical column at the prescribed site, with the same minority sign and
the same dependence coefficients. -/
@[expose] def Restores (q : C22ProjectiveRoot) (M : Finset F) (row : F → Fin 22)
    (j : Fin 22) (A : F → ℂ) (B η : ℂ) (col : F → Fin 22) (k : F) : Prop :=
  ∃ c : Fin 22, c22ActualSiteResidue c = k ∧
    η * (-1 : ℂ) ^ (c22ActualSiteParity c).val = -1 ∧
    (∀ r : F, r ≠ 1 → r ≠ -1 → c ≠ col r) ∧ entrySum q M row j A B c = 0

/-- The support refers to the original residue x, with coefficient A x, not a sorted
or relabelled support. -/
@[expose] def RowPattern (M : Finset F) (y : F) (A : F → ℂ) : Prop :=
  ∃ σ : F, (σ = 1 ∨ σ = -1) ∧ y ∈ M ∧ ∀ x : F, (x ∈ M ∧ A x ≠ 0) ↔ (y-x)^5 ≠ σ

/-- Scale the parity switch by the actual signed fifth power of d. -/
@[expose] noncomputable def adjusted (d : F) (η : ℂ) : ℂ := -(ink d : ℂ) * η

private theorem adjusted_unit (d : F) (hd : d ≠ 0) (η : ℂ) (hη : η = 1 ∨ η = -1) :
    adjusted d η = 1 ∨ adjusted d η = -1 := by
  rcases ink_unit _ hd with e | e <;> rcases hη with h | h <;> simp [adjusted, e, h]

private theorem minority_at_hole (d : F) (hd : d ≠ 0) (η : ℂ) (c : Fin 22)
    (hc : adjusted d η * (-1 : ℂ) ^ (c22ActualSiteParity c).val = (ink (-2*d) : ℂ)) :
    η * (-1 : ℂ) ^ (c22ActualSiteParity c).val = -1 := by
  have hu : (ink d : ℂ) ≠ 0 := by
    rcases ink_unit _ hd with e | e <;> simp [e]
  have hn : (ink (-2) : ℂ) = 1 := by
    simp [ink, show (-2 : F)^5 = 1 by decide]
  rw [adjusted, mul_assoc, ink_mul, hn, one_mul] at hc
  apply mul_left_cancel₀ (neg_ne_zero.mpr hu)
  rw [hc]
  ring

/-- The relative argument w is r's actual displacement from z+d. No row or column
label is silently replaced by a normalized one. -/
theorem plus_relative (q : C22ProjectiveRoot) (M : Finset F)
    (row : F → Fin 22) (j : Fin 22) (α : Fin 2)
    (hopp : α.val + (c22ActualSiteParity j).val = 1)
    (hrow : ∀ x ∈ M, c22ActualSiteParity (row x) = α ∧ c22ActualSiteResidue (row x) = x)
    (A : F → ℂ) (B η : ℂ) (hη : η = 1 ∨ η = -1)
    (col : F → Fin 22) (z d : F) (hd : d ≠ 0)
    (hcol : ∀ r : F, r ≠ 1 → r ≠ -1 → c22ActualSiteResidue (col r) = z+d*r)
    (hc : ∀ r : F, r ≠ 1 → r ≠ -1 →
      η * (-1 : ℂ) ^ (c22ActualSiteParity (col r)).val = colourSign plus r)
    (hdep : ∀ r : F, r ≠ 1 → r ≠ -1 → entrySum q M row j A B (col r) = 0)
    (w : F) (hw : w ≠ 0) (hw' : w ≠ -2*d) :
    residual q M (c22ActualSiteResidue j) (z+d) A B (adjusted d η) w = 0 := by
  let r := w/d + 1
  have he : d*(r-1) = w := by
    rw [show r-1 = w/d by unfold r; ring, mul_comm, div_mul_cancel₀ _ hd]
  have hp : r ≠ 1 := by
    intro e
    exact hw (by rw [← he, e, sub_self, mul_zero])
  have hm : r ≠ -1 := by
    intro e
    apply hw'
    exact he.symm.trans (by rw [e]; ring)
  have hv : c22ActualSiteResidue (col r) = (z+d)+w := by
    rw [hcol r hp hm]
    calc
      _ = (z+d)+d*(r-1) := by ring
      _ = _ := by rw [he]
  have hs : adjusted d η * (-1 : ℂ) ^ (c22ActualSiteParity (col r)).val =
      (ink w : ℂ) := by
    rw [adjusted, mul_assoc, hc r hp hm, plus_ink r hp hm, neg_mul_neg, ← ink_mul, he]
  have hu : adjusted d η ≠ 0 := by
    rcases adjusted_unit d hd η hη with e | e <;> simp [e]
  exact (entry_iff q M row j α hopp hrow A B _ hu (col r) (z+d) w hv hs).mp (hdep r hp hm)

/-- On the plus pattern the absent column is z−d. The constructed parent leaves out z+d. -/
theorem plus_parent (q : C22ProjectiveRoot) (M : Finset F) (hM : M.card = 7)
    (row : F → Fin 22) (j : Fin 22) (α : Fin 2)
    (hopp : α.val + (c22ActualSiteParity j).val = 1)
    (hrow : ∀ x ∈ M, c22ActualSiteParity (row x) = α ∧ c22ActualSiteResidue (row x) = x)
    (A : F → ℂ) (B η : ℂ) (hη : η = 1 ∨ η = -1)
    (col : F → Fin 22) (z d : F) (hd : d ≠ 0)
    (hcol : ∀ r : F, r ≠ 1 → r ≠ -1 → c22ActualSiteResidue (col r) = z+d*r)
    (hc : ∀ r : F, r ≠ 1 → r ≠ -1 →
      η * (-1 : ℂ) ^ (c22ActualSiteParity (col r)).val = colourSign plus r)
    (hdep : ∀ r : F, r ≠ 1 → r ≠ -1 → entrySum q M row j A B (col r) = 0) :
    Restores q M row j A B η col (z-d) ∧
    (B ≠ 0 → RowPattern M (c22ActualSiteResidue j) A) := by
  have he := adjusted_unit d hd η hη
  have hn : adjusted d η ≠ 0 := by rcases he with e | e <;> simp [e]
  have ha : -2*d ≠ 0 := mul_ne_zero (show (-2 : F) ≠ 0 by decide) hd
  have hv := plus_relative q M row j α hopp hrow A B η hη col z d hd hcol hc hdep
  constructor
  · have hzero := restore q M hM _ _ _ ha A B _ hv
    obtain ⟨c, hk, hs⟩ := signed_label (z+d) _ ha _ he
    have hnew : c22ActualSiteResidue c = z-d := hk.trans (by ring)
    refine ⟨c, hnew, minority_at_hole d hd η c hs, ?_, ?_⟩
    · intro r hp hm e
      have eq : z+d*r = z+d*(-1) := by
        rw [← hcol r hp hm, ← e, hnew]
        ring
      exact hm (mul_left_cancel₀ hd (add_left_cancel eq))
    · exact (entry_iff q M row j α hopp hrow A B _ hn c (z+d) _ hk hs).mpr hzero
  · intro hb
    exact support_class q M hM _ _ _ ha A B _ hb hn hv

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
