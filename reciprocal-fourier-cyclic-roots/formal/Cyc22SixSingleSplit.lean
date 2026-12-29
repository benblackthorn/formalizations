module

public import Cyc22SixSingleCenter

/-! Separate the shared signal before dividing; this change of basis is injective. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable (q : C22ProjectiveRoot) {M : Finset F} {y k : F} {A B : F → ℂ}

/-- Centered signal with contributions at the shared and shifted positions. -/
@[expose] noncomputable def splice (q : C22ProjectiveRoot) (β : Fin 2)
    (y z : F) (A B : F → ℂ) (r : F) : ℂ :=
  centre q y z A r + if r = y then shared β y B else 0

theorem splice_signal (hy : y ∈ M) (β : Fin 2) (z w : F) :
    signal q M y (splice q β y z A B) w =
      signal q M y (centre q y z A) w + shared β y B := by
  simp only [signal, splice, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul]
  simp [hy, capWave_zero]

theorem splice_nontrivial (hA : Within M A) (hB : Within {y,y+k} B)
    (hn : ¬ (A = 0 ∧ B = 0)) (β : Fin 2) (z : F) :
    ¬ (2 * shared β y B = 0 ∧ side q β y k z B = 0 ∧
      ∀ r ∈ M, splice q β y z A B r = 0) := by
  rintro ⟨ha,hb,hc⟩
  have hs := (mul_eq_zero.mp ha).resolve_left (by norm_num : (2 : ℂ) ≠ 0)
  have hsign : (-1 : ℂ)^β.val ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  apply hn
  constructor
  · funext r
    change A r = 0
    by_contra h
    have he := hc r (hA r h)
    simp only [splice, hs, ite_self, add_zero, centre] at he
    exact mul_ne_zero h (capWave_ne q _) he
  funext r
  change B r = 0
  by_contra h
  have hr := hB r h
  rw [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with hr | hr
  · subst r
    exact mul_ne_zero hsign h hs
  subst r
  exact mul_ne_zero (mul_ne_zero hsign h) (capWave_ne q _) hb

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
