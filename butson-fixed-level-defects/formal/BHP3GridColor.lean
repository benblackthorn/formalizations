module

public import BHP3GridSecondary

public section

/- The surviving coefficients, indexed without any choice of eigenbasis. -/
namespace BHP3Rect.Paired

/-- One complex parameter per allowed scalar entry and per allowed triple block. -/
abbrev Paint := Color → ℂ

/-- Keep scalar entries and use only the constant polynomial in each triple block. -/
noncomputable def ink (z : Paint) : Budget
  | .inl p => z (.inl p)
  | .inr (p,k) => if k = 0 then z (.inr p) else 0

/-- Retain scalar entries and just the constant coefficient of each triple block. -/
noncomputable def prune (x : Budget) : Paint
  | .inl p => x (.inl p)
  | .inr p => part x p 0

/-- Linear inclusion of scalar block parameters into the full polynomial parameters. -/
noncomputable def addColor : Paint →ₗ[ℂ] Budget where
  toFun := ink
  map_add' x y := by
    funext m
    rcases m with (p|⟨p,k⟩)
    · rfl
    · by_cases h : k = 0 <;> simp [ink,h]
  map_smul' c x := by
    funext m
    rcases m with (p|⟨p,k⟩)
    · rfl
    · by_cases h : k = 0 <;> simp [ink,h]

theorem prune_color (z : Paint) : prune (addColor z) = z := by
  change prune (ink z) = z
  funext m
  rcases m with (p|p) <;> simp [prune,part,ink]

theorem color_scalar (z : Paint) : ScalarOnly (addColor z) := by
  change ScalarOnly (ink z)
  intro p
  simp [part,ink]

theorem color_prune {x : Budget} (hx : ScalarOnly x) : addColor (prune x) = x := by
  change ink (prune x) = x
  funext m
  rcases m with (p|⟨p,k⟩)
  · rfl
  · fin_cases k
    · simp [ink,prune,part]
    · exact (hx p).1.symm
    · exact (hx p).2.symm

end BHP3Rect.Paired
