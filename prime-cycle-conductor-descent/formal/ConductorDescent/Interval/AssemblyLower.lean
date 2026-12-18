module

public import ConductorDescent.Interval.AssemblyConclusion
import ConductorDescent.Interval.LowerInterval

/-!
# The one-cycle and two-cycle part of the interval

Use the stronger lower-interval conclusion, including explicit
inventories and unconditional equality of the normalized sets.
-/

public section

namespace ConductorDescent.Interval.Assembly

universe u v

variable {k p : ℕ} {G : Type u} [Group G] [Fintype G]

theorem lower (hk : 1 < k) (ko : Odd k) (least : p = k.minFac)
    (n : 1 < Fintype.card G) (hi : Fintype.card G ≤ 4 * p - 1) (ft : FeitThompson G)
    (range : k.Prime ∨ Fintype.card G + 1 ≤ 2 * p)
    (some : (legendrePairs k G).Nonempty) : Result k p G := by
  obtain ⟨r, rp, rd, rh, only, length, lo, high, norm, hit, same⟩ :=
    interval_through_two_or_prime hk ko least n hi
      (range.imp_right fun le => le.lt_or_eq.imp_right fun eq => ⟨eq, ft⟩) some
  refine ⟨r, rp, rd, rh, only, length, lo, high, ?_, hit, fun _ => same⟩
  intro A B pair
  obtain ⟨a, b, ha, hb, pass, x, y, lags, inv⟩ := norm A B pair
  exact ⟨a, b, ha, hb, pass, x, y, lags, fun _ => inv⟩

end ConductorDescent.Interval.Assembly
