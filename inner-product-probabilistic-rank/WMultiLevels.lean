module

public import WMultiBase
import WProductLaw

/-! # Independent levels of a prediction -/

public section
noncomputable section
open Classical

namespace WalshRank

namespace Product

/-- Use one independent sample at each level for a single sign. -/
theorem sample_levels {n r : ℕ} (R : ℕ) (f : Table n) (hr : 1 ≤ r)
    (hf : IsSign f) (hp : PRank f r (1/3)) (amp : Amplify) :
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (M : Ω → Level R → CM n),
      (∀ w, 0 ≤ p w) ∧ (∑ w, p w) = 1 ∧
      (∀ w j, (M w j).rank ≤ (2*r)^(64*(j.val+1))) ∧
      ∀ x y j, (∑ w, if M w j x y = (f x y : ℂ) then 0 else p w)
        ≤ ((2:ℝ)^(2*(j.val+1)))⁻¹ := by
  have hl (j : Level R) := amp n r (2 * (j.val+1)) f hr (by omega) hf hp
  unfold PRank at hl
  choose Ω inst p M hnn hmass hM he using hl
  refine ⟨(∀ j, Ω j), inferInstance, (fun w => ∏ j, p j (w j)),
    (fun w j => M j (w j)), ?_, ?_, ?_, ?_⟩
  · exact fun w => Finset.prod_nonneg fun j _ => hnn j (w j)
  · rw [← Fintype.prod_sum p]
    simp [hmass]
  · intro w j
    rw [show 64*(j.val+1) = 32*(2*(j.val+1)) by omega]
    exact hM _ _
  · intro x y j
    apply (product_rejection p hmass j (fun a => M j a x y = (f x y : ℂ))).le.trans
    exact he _ _ _

end Product
end WalshRank
