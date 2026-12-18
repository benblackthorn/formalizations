module

public import ConductorDescent.Applications.ProgressionDigits

/-!
# The two internal equations and the mixed equation

Read the product lists in the two possible orders. Only the
third step needs a contribution from the other row.
-/

public section

namespace ConductorDescent.Progression

variable {A B : CyclicTime 29 → ℂ} {ζ : ℂ} {s : Fin 25}
  {K : Type*} [Field K] [CharP K 5] {ω : K}

private theorem products_zero (hp : SplitPair 6 A B) (hζ : IsPrimitiveRoot ζ 25)
    (ha : OnAxis A ζ s) (hb : OnAxis B ζ (7 * s))
    (hω : IsPrimitiveRoot ω 29) {d : Fin 25} (hd : d ≠ 0) :
    (∑ p ∈ pairs s d, coeff A ζ ω p.1 * bar K (coeff A ζ ω p.2)) +
    (∑ p ∈ pairs (7 * s) d, coeff B ζ ω p.1 * bar K (coeff B ζ ω p.2)) = 0 := by
  rw [← ha.products hζ, ← hb.products hζ]
  exact bin_sum hp (dvd_refl _) (SharpData.phase_nonzero hζ hd) hω

theorem internal_steps (hp : SplitPair 6 A B) (hζ : IsPrimitiveRoot ζ 25)
    (ha : OnAxis A ζ s) (hb : OnAxis B ζ (7 * s))
    (hs : s = 1 ∨ s = 7) (hω : IsPrimitiveRoot ω 29) :
    let f := coeff A ζ ω
    Five (f (-(2 * s))) (f (-s)) (f 0) (f s) (f (2 * s)) := by
  obtain ⟨_, _, _, _, h₁, h₂, _⟩ := separated hs
  obtain ⟨h, h', k, k', _⟩ := axis_pairs hs
  refine ⟨ha.total hζ hω hs, ?_, ?_⟩
  · have hh := products_zero hp hζ ha hb hω h₁
    rw [h, h'] at hh
    rcases hs with rfl | rfl <;>
      simpa (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty,
        add_zero, add_assoc] using hh
  have hk := products_zero hp hζ ha hb hω h₂
  rw [k, k'] at hk
  rcases hs with rfl | rfl <;>
    simpa (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.sum_empty,
      add_zero, add_assoc] using hk

theorem mixed_step (hp : SplitPair 6 A B) (hζ : IsPrimitiveRoot ζ 25)
    (ha : OnAxis A ζ s) (hb : OnAxis B ζ (7 * s))
    (hs : s = 1 ∨ s = 7) (hω : IsPrimitiveRoot ω 29) :
    let f := coeff A ζ ω
    let g := coeff B ζ ω
    third (f (-(2 * s))) (f (-s)) (f s) (f (2 * s)) +
      fourth (g (-(2 * (7 * s)))) (g (2 * (7 * s))) = 0 := by
  obtain ⟨_, _, _, _, _, _, h₃, _⟩ := separated hs
  obtain ⟨_, _, _, _, h, k⟩ := axis_pairs hs
  have hh := products_zero hp hζ ha hb hω h₃
  rw [h, k] at hh
  rcases hs with rfl | rfl <;>
    simpa (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, third, fourth] using hh

end ConductorDescent.Progression
