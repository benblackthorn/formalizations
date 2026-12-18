module

public import ConductorDescent.Applications.PentagonMap

/-!
# A sign obstruction at the second power

After multiplication by one or two, write a digit modulo
twenty-five as a centred residue r plus five times an integer k.
Send it to the digit 5r + 2k modulo ten. Whenever the differences
actually present on each row are preserved, this gives a pair over
the smaller alphabet. If its signs are trivial the other multiplier
works on the remaining residues.
-/

public section

namespace ConductorDescent.Pentagon

/-- Use the centred lift modulo five and turn its parity into a sign. -/
@[expose]
def signMap (a : Digit 5) (x : Digit 5) : Digit 2 :=
  let n := (a*x).val + 2
  ↑(5*(n%5) + 2*(n/5))

private theorem step_one : ∀ b c : Digit 2, 5*b = 5*c → ∃ z : Digit 5, 5*z = 0 ∧
    ∀ d, (signMap 1 (d+z) = c ↔ signMap 1 d = b) := by decide +kernel

private theorem step_two : ∀ b c : Digit 2, 5*b = 5*c → ∃ z : Digit 5, 5*z = 0 ∧
    ∀ d, (signMap 2 (d+z) = c ↔ signMap 2 d = b) := by decide +kernel

private theorem transfers {a : Digit 5} (ha : a = 1 ∨ a = 2) : Transfer (signMap a) := by
  rcases ha with rfl | rfl
  · exact ⟨by decide, step_one⟩
  exact ⟨by decide, step_two⟩

private theorem other_one : ∀ x y : Digit 5, 5*signMap 2 x = 0 → 5*signMap 2 y = 0 →
    signMap 1 (x-y) = signMap 1 x - signMap 1 y := by decide +kernel

private theorem other_two : ∀ x y : Digit 5, 5*signMap 1 x = 0 → 5*signMap 1 y = 0 →
    signMap 2 (x-y) = signMap 2 x - signMap 2 y := by decide +kernel

variable {u v : Word 5}

/-- Neither multiplier can transport the two rows to the signed alphabet. -/
@[expose]
def Obstructed (u v : Word 5) : Prop :=
  ∀ a : Digit 5, a = 1 ∨ a = 2 → ¬ (Respects (signMap a) u ∧ Respects (signMap a) v)

private theorem both_pure {w : Word 5} (h₁ : Pure (signMap 1 ∘ w))
    (h₂ : Pure (signMap 2 ∘ w)) : Pure w := by
  intro i
  exact (by decide +kernel : ∀ x : Digit 5, 5*signMap 1 x = 0 →
    5*signMap 2 x = 0 → 5*x = 0) _ (h₁ i) (h₂ i)

theorem obstructed (hc : Criterion 2) (hu : Complete u) (hv : Complete v)
    (h : Pooled u v) (hn : ¬ (Pure u ∧ Pure v)) : Obstructed u v := by
  have hp {a : Digit 5} (ha : a = 1 ∨ a = 2)
      (hu' : Respects (signMap a) u) (hv' : Respects (signMap a) v) :
      Pure (signMap a ∘ u) ∧ Pure (signMap a ∘ v) :=
    hc _ _ ((transfers ha).complete hu) ((transfers ha).complete hv)
      ((transfers ha).pooled h hu' hv')
  rintro a ha ⟨hu', hv'⟩
  obtain ⟨h₁, h₂⟩ := hp ha hu' hv'
  rcases ha with rfl | rfl
  · obtain ⟨h₃, h₄⟩ := hp (a := 2) (Or.inr rfl)
      (fun i j => other_two _ _ (h₁ i) (h₁ j)) (fun i j => other_two _ _ (h₂ i) (h₂ j))
    exact hn ⟨both_pure h₁ h₃, both_pure h₂ h₄⟩
  obtain ⟨h₃, h₄⟩ := hp (a := 1) (Or.inl rfl)
    (fun i j => other_one _ _ (h₁ i) (h₁ j)) (fun i j => other_one _ _ (h₂ i) (h₂ j))
  exact hn ⟨both_pure h₃ h₁, both_pure h₄ h₂⟩

end ConductorDescent.Pentagon
