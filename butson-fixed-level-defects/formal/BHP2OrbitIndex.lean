module

public import Mathlib.GroupTheory.Coset.Defs
public import Mathlib.GroupTheory.Index
public import Mathlib.SetTheory.Cardinal.Finite

public section

namespace BHP2Finite

variable {G Ω R : Type*} [Group G] [Finite R]
variable (C : Subgroup G) [Finite (G ⧸ C)]
variable (act : G → Ω → Ω)
variable (left : ∀ g h z, act (g * h) z = act g (act h z))
variable (y : Ω) (seed : R → Ω)
variable (short : ∀ c : C, ∃ i : R, act (c : G) y = seed i)

include left short in
/-- Distinct sites in the large orbit inject into left cosets times short-orbit labels. -/
theorem orbit_bound {J : Type*} (path : J → Ω)
    (distinct : Function.Injective path)
    (hits : ∀ j : J, ∃ g : G, act g y = path j) :
    Nat.card J ≤ C.index * Nat.card R := by
  have slot (j : J) : ∃ p : (G ⧸ C) × R, act p.1.out (seed p.2) = path j := by
    obtain ⟨g, hg⟩ := hits j
    obtain ⟨c, hc⟩ := QuotientGroup.mk_out_eq_mul C g
    obtain ⟨i, hi⟩ := short (c⁻¹)
    refine ⟨((g : G ⧸ C), i), ?_⟩
    change act (g : G ⧸ C).out (seed i) = path j
    rw [← hi, ← left, hc]
    change act (g * (c : G) * (c : G)⁻¹) y = path j
    rw [mul_assoc, mul_inv_cancel, mul_one, hg]
  let code (j : J) := Classical.choose (slot j)
  have inj : Function.Injective code := by
    intro i j e
    apply distinct
    exact (Classical.choose_spec (slot i)).symm.trans
      ((congrArg (fun p : (G ⧸ C) × R => act p.1.out (seed p.2)) e).trans
        (Classical.choose_spec (slot j)))
  rw [C.index_eq_card, ← Nat.card_prod]
  exact Nat.card_le_card_of_injective code inj

include left short in
/-- At L=mB the plant supplies L+1 hits. Only the seed label set has size m. -/
theorem plant_index {m B : ℕ} (size : Nat.card R = m) (path : Fin (m * B + 1) → Ω)
    (distinct : Function.Injective path)
    (hits : ∀ j, ∃ g : G, act g y = path j) : B < C.index := by
  have bound := orbit_bound C act left y seed short path distinct hits
  rw [Nat.card_fin, size] at bound
  by_contra hn
  have le := Nat.mul_le_mul_right m (le_of_not_gt hn)
  rw [Nat.mul_comm B m] at le
  exact (Nat.not_succ_le_self _) (bound.trans le)

end BHP2Finite
