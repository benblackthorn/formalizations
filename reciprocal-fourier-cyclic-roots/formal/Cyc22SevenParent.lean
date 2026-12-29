module

public import Cyc22SevenSupport
public import Cyc22SevenUnique

/-!
# Physical signed column restoration

Use the exact column c, not an unlabeled transform zero.
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- The action of the same eight labelled coefficients on one physical column. -/
@[expose] noncomputable def entrySum (q : C22ProjectiveRoot) (M : Finset F)
    (row : F → Fin 22) (j : Fin 22) (A : F → ℂ) (B : ℂ) (c : Fin 22) : ℂ :=
  (∑ x ∈ M, A x * q.val ^ ((row x).val * c.val)) + B * q.val ^ (j.val*c.val)

/-- A column-sign unit can be cancelled without changing the physical zero set. -/
theorem entry_iff (q : C22ProjectiveRoot) (M : Finset F)
    (row : F → Fin 22) (j : Fin 22) (α : Fin 2)
    (hopp : α.val + (c22ActualSiteParity j).val = 1)
    (hrow : ∀ x ∈ M, c22ActualSiteParity (row x) = α ∧ c22ActualSiteResidue (row x) = x)
    (A : F → ℂ) (B η : ℂ) (hη : η ≠ 0) (c : Fin 22) (h r : F)
    (hv : c22ActualSiteResidue c = h+r)
    (hc : η * (-1 : ℂ) ^ (c22ActualSiteParity c).val = (ink r : ℂ)) :
    entrySum q M row j A B c = 0 ↔
      residual q M (c22ActualSiteResidue j) h A B η r = 0 := by
  let y := c22ActualSiteResidue j
  let b := (c22ActualSiteParity c).val
  let p := (-1 : ℂ) ^ (α.val * b)
  change η * (-1 : ℂ)^b = (ink r : ℂ) at hc
  have hp : p ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hpp : p*p = 1 := by
    unfold p
    rw [← mul_pow]
    simp
  have hs : p * (-1 : ℂ) ^ ((c22ActualSiteParity j).val * b) = (-1 : ℂ)^b := by
    unfold p
    rw [← pow_add, ← add_mul, hopp, one_mul]
  have maj : η * p * (∑ x ∈ M, A x * q.val ^ ((row x).val * c.val)) =
      η * majorityWave q M y h 1 A r * capWave q (y*(h+r)) := by
    rw [majorityWave, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [original_entry, (hrow x hx).1, (hrow x hx).2, hv, one_mul]
    change η * p * (A x * (p * capWave q (x*(h+r)))) = _
    calc
      _ = η * A x * (p*p) * capWave q (x*(h+r)) := by ring
      _ = η * A x * (capWave q ((x-y)*(h+r)) * capWave q (y*(h+r))) := by
        rw [hpp, mul_one, ← capWave_add, show (x-y)*(h+r)+y*(h+r) = x*(h+r) by ring]
      _ = _ := by ring
  have single : η * p * (B * q.val ^ (j.val*c.val)) =
      B * (ink r : ℂ) * capWave q (y*(h+r)) := by
    rw [original_entry, hv]
    calc
      _ = B * (η * (p * (-1 : ℂ)^((c22ActualSiteParity j).val * b))) *
          capWave q (y*(h+r)) := by unfold y b; ring
      _ = _ := by rw [hs, hc]
  have he : η * p * entrySum q M row j A B c =
      residual q M y h A B η r * capWave q (y*(h+r)) := by
    rw [entrySum, mul_add, maj, single, residual, add_mul]
  constructor
  · intro hz
    rw [hz, mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_right (capWave_ne q _)
  · intro hz
    change residual q M y h A B η r = 0 at hz
    rw [hz, zero_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero hη hp)

/-- Every signed nonzero relative residue has an actual physical lift. -/
theorem signed_label (h a : F) (ha : a ≠ 0) (η : ℂ) (hη : η = 1 ∨ η = -1) :
    ∃ c : Fin 22, c22ActualSiteResidue c = h+a ∧
      η * (-1 : ℂ) ^ (c22ActualSiteParity c).val = (ink a : ℂ) := by
  have hs : (ink a : ℂ) = 1 ∨ (ink a : ℂ) = -1 := by
    rcases fifth_sign a ha with he | he
    · left
      simp [ink, he]
    · right
      simp [ink, he, show (-1 : F) ≠ 1 by decide]
  have hb : ∃ b : Fin 2, η * (-1 : ℂ)^b.val = (ink a : ℂ) := by
    rcases hη with hη | hη <;> rcases hs with hs | hs
    · exact ⟨0, by simp [hη, hs]⟩
    · exact ⟨1, by simp [hη, hs]⟩
    · exact ⟨1, by simp [hη, hs]⟩
    · exact ⟨0, by simp [hη, hs]⟩
  obtain ⟨b, hb⟩ := hb
  refine ⟨c22ActualSiteAtCRT b (h+a), c22ActualSiteAtCRT_residue _ _, ?_⟩
  rw [c22ActualSiteAtCRT_parity]
  exact hb

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
end
