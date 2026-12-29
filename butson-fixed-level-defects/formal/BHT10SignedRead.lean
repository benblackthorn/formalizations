module

public import BHT10SignedChirp

public section

/-! Same-sheet exponents are permutations off the diagonal. Mixed
exponents miss d-2, so the common signed coefficient must be zero.
This uses Φ₅ on rational rows, not on arbitrary complex velocities. -/
namespace BHT10.OrderTen.FiveCycle
local notation "Key" => (ZMod 5)
private theorem pick (u a c b : Key) (hu : u ≠ 0) (hac : a ≠ c) (v : Key → ℚ) :
    bucket (rate u a c) v (rate u a c b) = v b := by
  unfold bucket
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  · rw [ite_eq_left rfl]
  intro y _ hy
  apply ite_eq_right
  intro e
  have cancel : ∀ z w : Key, z ≠ 0 → z*w = 0 → w = 0 := by decide
  apply hy
  apply sub_eq_zero.mp
  apply cancel (c-a) _ (sub_ne_zero.mpr (Ne.symm hac))
  apply cancel u _ hu
  apply cancel 2 _ (by decide)
  calc
    2*(u*((c-a)*(y-b))) = rate u a c y - rate u a c b := by unfold rate; ring
    _ = 0 := sub_eq_zero.mpr e

variable {ξ : ℂ} {X : Velocity}

private theorem flatten (hz : IsPrimitiveRoot ξ 5) (hx : rationalRow ξ X)
    (s : Bool) (r l : Key) (hu : chirp s false ≠ 0) (hv : chirp s true ≠ 0)
    (h : chirp s true*r = chirp s false)
    (g : chirp s true*(1-2*r*l) = chirp s false) :
    Flat (panel X s false) (panel X s true) r l := by
  intro a c b
  by_cases hac : a = c
  · subst c
    unfold packet
    ring
  have get (y : Key) : sameCoeff X s a c (rate (chirp s false) a c y) =
      packet (panel X s false) (panel X s true) r l a c y := by
    have m : rate (chirp s false) a c y = rate (chirp s true) a c (r*(y+l*(a+c))) :=
      match_phase _ _ _ _ h g a c y
    rw [sameCoeff, pick _ _ _ y hu hac, m, pick _ _ _ _ hv hac]
    unfold packet delta panel
    ring
  rw [← get b, ← get 0]
  exact same_constant hz hx s a c _ _

private theorem miss_two (d m b : Key) : d-(b-m)^2 ≠ d-2 := by
  intro e
  apply (show ∀ x : Key, x^2 ≠ 2 by decide) (b-m)
  calc
    (b-m)^2 = d-(d-(b-m)^2) := by ring
    _ = 2 := by rw [e]; ring

private theorem missing (f : Key → ℚ) (d m : Key) :
    (∑ b : Key, if d-(b-m)^2 = d-2 then f b else 0) = 0 := by
  refine Finset.sum_eq_zero (fun b _ => ?_)
  rw [ite_eq_right (miss_two d m b)]

theorem mixed_vanish (hz : IsPrimitiveRoot ξ 5) (hx : rationalRow ξ X)
    (a c k : Key) : signedCoeff X a c k = 0 := by
  rw [mixed_constant hz hx a c k (2*(a-c)^2-2)]
  simp only [signedCoeff, left_phase, right_phase]
  rw [missing (rowDelta X a c true) (2*(a-c)^2) (2*a-c),
    missing (rowDelta X a c false) (2*(a-c)^2) (2*c-a), sub_zero]

theorem physical_inputs (hz : IsPrimitiveRoot ξ 5) (hx : rationalRow ξ X) :
    Flat (panel X false false) (panel X false true) 2 1 ∧
    Flat (panel X true false) (panel X true true) 3 3 ∧
    (∀ a c, signedCoeff X a c (2*(a-c)^2) = 0) ∧
    (∀ a c, signedCoeff X a c (2*(a-c)^2-1) = 0) := by
  exact ⟨flatten hz hx false 2 1 (by decide) (by decide) (by decide) (by decide),
    flatten hz hx true 3 3 (by decide) (by decide) (by decide) (by decide),
    fun a c => mixed_vanish hz hx a c _, fun a c => mixed_vanish hz hx a c _⟩

theorem strips (hz : IsPrimitiveRoot ξ 5) (hx : rationalRow ξ X) :
    ∃ R C : Bool → Key → ℚ, ∀ s t a b, X (s,a) (t,b) = R s a + C t b := by
  obtain ⟨ht,hb,hm,hf⟩ := physical_inputs hz hx
  obtain ⟨R,C,L₀,L₁,h,h₀,h₁⟩ := post_center X ht hb hm
  obtain ⟨e₀,e₁⟩ := profiles_zero h h₀ h₁ hf
  refine ⟨R,C,?_⟩
  intro s t a b
  cases s <;> cases t <;> simp [h.tl, h.tr, h.bl, h.br, e₀, e₁]

end BHT10.OrderTen.FiveCycle
