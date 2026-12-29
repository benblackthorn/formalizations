module

public import Cyc22TwelveEightPowers

/-! Each nonzero fifth-power class is one orbit, not merely an invariant set. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

theorem full_orbit {k z : F} (n : k ≠ 1) (p : k ^ 5 = 1) (hz : z ≠ 0) :
    Finset.univ.image (fun i : Fin 5 => k ^ i.val * z) = Plane.paint 0 (z ^ 5) := by
  apply Finset.eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    rw [Plane.color, sub_zero, mul_pow, ← pow_mul, Nat.mul_comm i.val 5,
      pow_mul, p, one_pow, one_mul]
  · rw [Finset.card_image_of_injOn (five_distinct n p hz).injOn, Finset.card_univ,
      Fintype.card_fin]
    exact Plane.paint_le _ _

/-- Every nonzero fifth-power fibre of the translated column keys carries a single sign. -/
abbrev Uniform (V : Shore) (h : F) : Prop :=
  ∀ {w z : F}, z ≠ 0 → w ^ 5 = z ^ 5 → shade V h w = shade V h z

theorem Frame.uniform {q : C22ProjectiveRoot} {U V : Shore} {X : Keys} {t h : F}
    (fr : Frame U V X t h) (same : Same q V X t h) : Uniform V h := by
  obtain ⟨k, n, p, stable⟩ := fr.stable same
  intro w z hz e
  have power (i : ℕ) : shade V h (k ^ i * z) = shade V h z := by
    induction i with
    | zero => rw [pow_zero, one_mul]
    | succ i ih => rw [pow_succ', mul_assoc, stable, ih]
  have mem : w ∈ Plane.paint 0 (z ^ 5) := Plane.color.mpr (by rw [sub_zero, e])
  rw [← full_orbit n p hz] at mem
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp mem
  exact power i.val

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight
