module

public import BHT4TowerDefects

public section

/- The only analytic inputs below are the two literal pre-dephasing
   limits. Neither asymptotic is postulated for the anchored row ranks. -/
namespace BHT4Block.Tower

open BHT4Block.Physical
open BHP3Rect.Level (BH5 attainable)
open BHP3Rect.Numbered (defects)

variable (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5)

/-- Orders, exact levels and dephased rates at every choice of tensor anchors. -/
@[expose] def Conclusion (c g : ℕ) : Prop :=
  (∀ r : ℕ, 0 < r → Fintype.card (Word r) = 10^r ∧
    BH5 (matrix ζ hζ r) ∧ IsLeast (attainable (matrix ζ hζ r)) 5) ∧
  ∀ a : (r : ℕ) → Word r,
    Rates c g (fun r => ((defects (matrix ζ hζ r) (a r)).1 : ℝ))
      (fun r => ((defects (matrix ζ hζ r) (a r)).2 : ℝ))

theorem from_signed (hc : SignedMoment (C ζ hζ)) (hg : SignedMoment (G ζ hζ)) :
    Conclusion ζ hζ (dimension (C ζ hζ)) (dimension (G ζ hζ)) := by
  refine ⟨fun r hr => ⟨order r,hadamard ζ hζ r,exact_level ζ hζ r hr⟩,?_⟩
  intro a
  have real_eq : (fun r => ((defects (matrix ζ hζ r) (a r)).1 : ℝ)) =
      dephased (C ζ hζ) := funext fun r => (actual_defects ζ hζ r (a r)).1
  have rat_eq : (fun r => ((defects (matrix ζ hζ r) (a r)).2 : ℝ)) =
      dephased (G ζ hζ) := funext fun r => (actual_defects ζ hζ r (a r)).2
  rw [real_eq,rat_eq]
  exact fixed_space_rates ζ hζ hc hg

end BHT4Block.Tower
