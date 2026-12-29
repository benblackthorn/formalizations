module

public import BHP3DiagonalDirect

import Mathlib.Algebra.BigOperators.Fin

public section

/- Four character wheels, not one copy per distinct eigenvalue.
The special cubic runs through the opposite reciprocal bit. -/
namespace BHP3Rect.Spectrum.Listed

theorem route_sum (f : Route → ℕ) :
    (∑ k : Fin 4, f (direct k)) = (∑ u, f u) ∧
    (∑ k : Fin 4, f (flip (direct k))) = (∑ u, f u) := by
  rw [Fintype.sum_prod_type, sum_bool, sum_bool, sum_bool]
  constructor
  · rw [Fin.sum_univ_four]
    change f (false,false)+f (true,false)+f (false,true)+f (true,true) = _
    ring1
  · rw [Fin.sum_univ_four]
    change f (false,true)+f (true,true)+f (false,false)+f (true,false) = _
    ring1

theorem remaining_sum (f : Fin 4 → ℕ) : (∑ k, f (remaining k)) = ∑ k, f k := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  change f 2 + f 0 + f 1 + f 3 = _
  ring1

/-- Sum over the three roots for a fixed parameter choice and multiplicity class. -/
@[expose] def rootSum (f : Point → ℕ) (b : Bool) (u : Route) : ℕ :=
  ∑ i : Fin 3, f (.inr ((u,i),b))

theorem pick_sum (f : Point → ℕ) (a : Static) (u : Route) (b : Bool) :
    (∑ i : Bits, f (pick a u b i)) = f (.inl a) + rootSum f b u := by
  rw [Fintype.sum_prod_type, sum_bool, sum_bool, sum_bool, rootSum, Fin.sum_univ_three]
  simp only [pick]
  ring1

theorem center_sum (f : Point → ℕ) :
    (∑ i : Bits, f (central i)) = 3 * f gauge + f (.inl (.inl true)) := by
  rw [Fintype.sum_prod_type, sum_bool, sum_bool, sum_bool]
  change f gauge + f gauge + (f gauge + f (.inl (.inl true))) = _
  ring1

theorem coarse (f : Point → ℕ) :
    (∑ j : Pack, f (addressOf j)) =
      (3*f gauge + f (.inl (.inl true))) +
        ∑ k : Fin 4, (4 * (f gauge + rootSum f false (direct k)) +
          2 * (f (.inl (.inr (remaining k))) + rootSum f true (flip (direct k)))) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  change (∑ ν : Plane, ∑ i : Bits, f (frame (atlas.symm ν) i)) = _
  rw [← Equiv.sum_comp atlas (fun ν => ∑ i : Bits, f (frame (atlas.symm ν) i))]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type
    (fun v : Fin 4 × Shell => ∑ i : Bits, f (frame (.inr v) i))]
  change (∑ i : Bits, f (central i)) +
    (∑ k : Fin 4, ∑ j : Shell, ∑ i : Bits, f (frame (.inr (k,j)) i)) = _
  rw [center_sum]
  apply congrArg ((3*f gauge + f (.inl (.inl true))) + ·)
  apply Finset.sum_congr rfl
  intro k _
  rw [Fintype.sum_sum_type]
  simp only [frame, pick_sum, Finset.sum_const, Finset.card_univ,
    show Fintype.card Bits = 4 by decide, show Fintype.card Bool = 2 by decide,
    smul_eq_mul, gauge]

end BHP3Rect.Spectrum.Listed
