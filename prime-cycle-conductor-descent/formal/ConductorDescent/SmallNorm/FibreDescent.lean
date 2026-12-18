module

public import ConductorDescent.SmallNorm.FibreComplete
public import ConductorDescent.SmallNorm.TenExceptional

/-!
# A short pair requires the factor seven

If all corrected lags split into triangles and pentagons,
the fifth powers already give a contradiction. After removing
larger primes, the sole remaining obstruction to such a splitting
is the presence of seven in the alphabet order.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Boundary

universe u

variable {G : Type u} [Group G] [Fintype G] {A B : G → ℂ} {k : ℕ}

theorem short_failure (ho : Odd k) (dvd : 3 ∣ k) (size : Fintype.card G = 10)
    (left : ShortRow k (rowBag A)) (right : ShortRow k (rowBag B)) :
    ∃ t, t ≠ 1 ∧ ¬ShortLag k A B t := by
  by_contra! lags
  exact (Fibre.data ho size left right lags).false dvd

theorem short_needs_seven (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 10)
    (pair : (A, B) ∈ legendrePairs k G) (left : ShortRow k (rowBag A))
    (right : ShortRow k (rowBag B)) : 7 ∣ k := by
  by_contra avoid
  obtain ⟨m, sub, odd, min, small, C, D, next, a, b⟩ :=
    short_small_primes ho least size pair left right
  have gap := gap_of_absent odd min (fun e => avoid (dvd_trans e sub))
    (fun e => (by decide : ¬11 ≤ 7) (small 11 (by decide) e))
    (fun e => (by decide : ¬13 ≤ 7) (small 13 (by decide) e))
  have dvd : 3 ∣ m := min.symm ▸ Nat.minFac_dvd m
  obtain ⟨t, ne, bad⟩ := short_failure odd dvd size a b
  exact bad (short_lags odd.pos gap size next a b t ne)

end ConductorDescent.SmallNorm.Time.Ten
