module

public import BHP9GridJet

public section

/- The word order chosen by the induction is immaterial only for the derivative
   at the identity. No commutation of the actual paths is asserted. -/
noncomputable section
namespace BHP9.Packing

variable {G J : Type} [Group G] [Fintype J] [DecidableEq J]

/-- Tangent matrix realized by a path from the identity with entrywise strict derivatives. -/
@[expose] def Velocity (A : G →* Matrix J J ℂ) (Y : Matrix J J ℂ) : Prop :=
  ∃ γ : ℝ → G, γ 0 = 1 ∧ ∀ i j, HasStrictDerivAt (fun t => A (γ t) i j) (Y i j) 0

theorem product_paths (A : G →* Matrix J J ℂ) (Y : Fin 15 → Matrix J J ℂ)
    (paths : ∀ k, Velocity A (Y k)) (s : Finset (Fin 15)) :
    ∃ φ : Chart → G, φ 0 = 1 ∧
      ∀ i j, Jet (fun v => A (φ v) i j) (fun v => ∑ k ∈ s, v k • Y k i j) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1,rfl,fun i j => ?_⟩
    simp only [Finset.sum_empty]
    exact Jet.constant _
  | @insert k s hk ih =>
    obtain ⟨φ,hφ,dφ⟩ := ih
    obtain ⟨γ,hγ,dγ⟩ := paths k
    refine ⟨fun v => γ (v k) * φ v, ?_, fun i j => ?_⟩
    · change γ 0 * φ 0 = 1
      rw [hγ,hφ,one_mul]
    · have a : A (γ ((0 : Chart) k)) = 1 := by
        change A (γ 0) = 1
        rw [hγ,map_one]
      have b : A (φ 0) = 1 := by rw [hφ,map_one]
      have hop := Jet.identity_product (fun v => A (γ (v k))) (fun v => A (φ v))
        (fun a b v => v k • Y k a b)
        (fun a b v => ∑ l ∈ s, v l • Y l a b)
        a b (fun a b => Jet.slot (dγ a b) k) dφ i j
      simpa only [map_mul, Finset.sum_insert hk] using hop

end BHP9.Packing
end
