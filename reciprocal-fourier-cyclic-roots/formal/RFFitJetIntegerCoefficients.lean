module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

public section

namespace RF.CyclicRootRoles.FitJets

open scoped BigOperators

/- A signed integer coefficient vector of the group ring of C_p is
identically zero if both its primitive-character and augmentation
evaluations vanish. The coefficient-equality theorem is stock Mathlib. -/
theorem cyclic_coefficients_zero {K : Type*} [Field K] [CharZero K]
    {p : ℕ} {ζ : K} (hp : p.Prime) (hζ : IsPrimitiveRoot ζ p)
    (c : Fin p → ℤ)
    (hz : ∑ i : Fin p, (c i : K) * ζ ^ i.val = 0)
    (h1 : ∑ i : Fin p, c i = 0) : ∀ i, c i = 0 := by
  have he : ∀ i j, c i = c j :=
    (IsPrimitiveRoot.sum_eq_zero_iff_forall_eq_int hp hζ c).mp hz
  intro i
  have hs : (∑ j : Fin p, c j) = (p : ℤ) * c i := by
    calc
      (∑ j : Fin p, c j) = ∑ j : Fin p, c i :=
        Finset.sum_congr rfl fun j _ => he j i
      _ = _ := by simp
  have hn : (p : ℤ) ≠ 0 := by
    intro hcast
    exact hp.ne_zero (Int.ofNat.inj hcast)
  exact (mul_eq_zero.mp (hs.symm.trans h1)).resolve_left hn

end RF.CyclicRootRoles.FitJets
