module

public import ConductorDescent.Applications.CensusUnits

/-!
# All automorphisms of the time group

The image of the generator determines the map. The inverse image
of the generator gives an inverse for this multiplier, and all
units modulo twenty-four are involutions.
-/

public section

namespace ConductorDescent.Census

/-- A time unit acting on the multiplicative form of the time group. -/
@[expose]
def timeEquiv {m : ZMod 24} (hm : m * m = 1) : CyclicTime 24 ≃* CyclicTime 24 where
  toEquiv := (Multiplicative.toAdd.trans (timePerm hm)).trans Multiplicative.ofAdd
  map_mul' x y := congrArg Multiplicative.ofAdd (mul_add m x.toAdd y.toAdd)

theorem time_form (σ : CyclicTime 24 ≃* CyclicTime 24) :
    ∃ m : ZMod 24, m * m = 1 ∧
      ∀ x, σ (Multiplicative.ofAdd x) = Multiplicative.ofAdd (m * x) := by
  let m := (σ (Multiplicative.ofAdd 1)).toAdd
  have hp (x : ZMod 24) (n : ℕ) :
      (Multiplicative.ofAdd x) ^ n = Multiplicative.ofAdd (x * (n : ZMod 24)) := by
    induction n with
    | zero => rw [pow_zero, Nat.cast_zero, mul_zero]; rfl
    | succ n ih => rw [pow_succ, ih, Nat.cast_succ, mul_add, mul_one]; rfl
  have he (x : ZMod 24) :
      σ (Multiplicative.ofAdd x) = Multiplicative.ofAdd (m * x) := by
    have h := map_pow σ (Multiplicative.ofAdd 1) x.val
    rw [hp, one_mul, ZMod.natCast_zmod_val] at h
    rw [h]
    exact (hp m x.val).trans (by rw [ZMod.natCast_zmod_val])
  obtain ⟨y, hy⟩ := σ.surjective (Multiplicative.ofAdd 1)
  have hu : m * y.toAdd = 1 :=
    Multiplicative.ofAdd.injective ((he y.toAdd).symm.trans hy)
  exact ⟨m, (by decide : ∀ u v : ZMod 24, u * v = 1 → u * u = 1) _ _ hu, he⟩

end ConductorDescent.Census
