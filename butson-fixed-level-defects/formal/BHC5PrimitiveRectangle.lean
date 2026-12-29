module

public import BHP3LevelCross
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

/-! Use the same attainable set as the finite seed. The lower witness
remains valid after arbitrary row and column factors: no cancellation
by a possibly zero entry is needed. -/

noncomputable section
open BHP3Rect
namespace Butson.SheetMeasure.Physical

variable {I : Type} {H : Matrix I I ℂ} {ξ : ℂ} {q : ℕ}

theorem forced_order (hz : IsPrimitiveRoot ξ q) (a i b j : I)
    (cross : H i j * H a b = ξ * (H i b * H a j)) (r c : I → ℂ)
    (k : ℕ) (all : ∀ p t, (r p * H p t * c t) ^ k = 1) : q ∣ k := by
  have e : (r i * H i j * c j) * (r a * H a b * c b) =
      ξ * ((r i * H i b * c b) * (r a * H a j * c j)) := by
    calc
      _ = (r i * r a * c j * c b) * (H i j * H a b) := by ring
      _ = _ := by rw [cross]; ring
  apply (hz.pow_eq_one_iff_dvd k).mp
  have raised := congrArg (fun z : ℂ => z ^ k) e
  change ((r i * H i j * c j) * (r a * H a b * c b)) ^ k =
    (ξ * ((r i * H i b * c b) * (r a * H a j * c j))) ^ k at raised
  rw [mul_pow, all, all, mul_pow, mul_pow, all, all, one_mul, mul_one] at raised
  exact raised.symm

theorem least_from_cross [NeZero q] (hz : IsPrimitiveRoot ξ q) (a i b j : I)
    (cross : H i j * H a b = ξ * (H i b * H a j))
    (upper : ∀ p t, H p t ^ q = 1) : IsLeast (Level.attainable H) q := by
  constructor
  · refine ⟨Nat.pos_of_ne_zero (NeZero.ne q), fun _ => 1, fun _ => 1,
      fun _ => by simp, fun _ => by simp, ?_⟩
    intro p t
    rw [one_mul, mul_one, upper]
  · rintro k ⟨pos, r, c, _, _, all⟩
    exact Nat.le_of_dvd pos (forced_order hz a i b j cross r c k all)

end Butson.SheetMeasure.Physical
end
