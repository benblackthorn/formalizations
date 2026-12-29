module

public import Order25FifthCensusStatement
public import Order25LinesEntries

/-! With permutations fixed, unit rephasings between fifth-root matrices can be replaced by
fifth-root rephasings. -/

public section

namespace LegendrePairs.Order25.FifthCensus

theorem fixed_permutation_unit_iff_fifth
    (H K : Square) (r c : Equiv.Perm Axis)
    (hH : ∀ i j, H i j ^ 5 = 1)
    (hK : ∀ i j, K i j ^ 5 = 1) :
    (∃ a b : Axis → ℂ, unitGain a ∧ unitGain b ∧
      ∀ i j, K i j = H (r i) (c j) * a i * b j) ↔
    (∃ a b : Axis → ℂ, (∀ i, a i ^ 5 = 1) ∧
      (∀ j, b j ^ 5 = 1) ∧
      ∀ i j, K i j = H (r i) (c j) * a i * b j) := by
  classical
  constructor
  · rintro ⟨a, b, _, _, h⟩
    have hX (i j : Axis) :
        ∃ t, Lines.tone t = H (r i) (c j) :=
      Lines.tone_onto _ (hH (r i) (c j))
    have hY (i j : Axis) : ∃ t, Lines.tone t = K i j :=
      Lines.tone_onto _ (hK i j)
    let X : Lines.Expo := fun i j => Classical.choose (hX i j)
    let Y : Lines.Expo := fun i j => Classical.choose (hY i j)
    have x (i j : Axis) : Lines.tone (X i j) = H (r i) (c j) :=
      Classical.choose_spec (hX i j)
    have y (i j : Axis) : Lines.tone (Y i j) = K i j :=
      Classical.choose_spec (hY i j)
    have gain (i j : Axis) :
        Lines.tone (Y i j) = Lines.tone (X i j) * a i * b j := by
      rw [y i j, x i j]
      exact h i j
    obtain ⟨α, β, e⟩ := Lines.gain_split gain
    refine ⟨fun i => Lines.tone (α i), fun j => Lines.tone (β j),
      fun i => Lines.tone_fifth (α i), fun j => Lines.tone_fifth (β j), ?_⟩
    intro i j
    calc
      K i j = Lines.tone (Y i j) := (y i j).symm
      _ = Lines.tone (X i j) * Lines.tone (α i) * Lines.tone (β j) := by
        rw [e i j, Lines.tone_add, Lines.tone_add]
      _ = H (r i) (c j) * Lines.tone (α i) * Lines.tone (β j) := by
        rw [x i j]
  · rintro ⟨a, b, ha, hb, h⟩
    have unit_of_fifth (g : Axis → ℂ) (hg : ∀ i, g i ^ 5 = 1) :
        unitGain g := by
      intro i
      obtain ⟨t, ht⟩ := Lines.tone_onto _ (hg i)
      rw [← ht]
      exact Lines.tone_unit t
    exact ⟨a, b, unit_of_fifth a ha, unit_of_fifth b hb, h⟩

end LegendrePairs.Order25.FifthCensus
