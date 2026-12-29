module

public import Cyc22BalancedPull
public import Cyc22BalancedShiftSeed

/-!
# The same root and the reciprocal row and column scalings
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- First absorb the column-center phase on each translated, scaled row. -/
@[expose] noncomputable def signal (q : C22ProjectiveRoot) (y k z : F)
    (a : Signal) : Signal :=
  fun x => capWave q (z*(k*x)) * a (y+k*x)

theorem signal_live (q : C22ProjectiveRoot) (y k z : F) (hk : k ≠ 0) {a : Signal}
    (ha : a ≠ 0) : ∃ x, signal q y k z a x ≠ 0 := by
  by_contra hn
  apply ha
  funext t
  obtain ⟨x,rfl⟩ := (changeOfLabel y k hk).surjective t
  have hz : signal q y k z a x = 0 := Classical.byContradiction fun he => hn ⟨x,he⟩
  unfold signal at hz
  exact (mul_eq_zero.mp hz).resolve_left (capWave_ne q _)

theorem signed_change (q : C22ProjectiveRoot) (y k z : F) (hk : k ≠ 0)
    (a : Signal) (d : F) : ft q a (z+k⁻¹*d) =
      capWave q ((z+k⁻¹*d)*y) * readAt q 1 (signal q y k z a) d := by
  let t := z+k⁻¹*d
  have reindex := (changeOfLabel y k hk).sum_comp (fun i => a i * capWave q (t*i))
  rw [ft_wave, ← reindex, readAt, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  change a (y+k*x) * capWave q (t*(y+k*x)) =
    capWave q (t*y) * (((1:ℤ):ℂ) * (capWave q (d*x) * (capWave q (z*(k*x)) * a (y+k*x))))
  have hp : t*(y+k*x) = t*y + (d*x + z*(k*x)) := by
    calc
      _ = t*y + ((k⁻¹*k)*(d*x) + z*(k*x)) := by unfold t; ring
      _ = _ := by rw [inv_mul_cancel₀ hk, one_mul]
  rw [hp, capWave_add, capWave_add q (d*x), Int.cast_one]
  ring

theorem read_zero (q : C22ProjectiveRoot) (y k z : F) (hk : k ≠ 0)
    {a : Signal} {T : Finset F} (h : Zeros T (ft q a)) (d : F)
    (hd : d ∈ pull z k⁻¹ T) : readAt q 1 (signal q y k z a) d = 0 := by
  have e := h _ (pull_mem.mp hd)
  rw [signed_change q y k z hk] at e
  exact (mul_eq_zero.mp e).resolve_left (capWave_ne q _)

/-- At x=0 the discarded term may be arbitrary. Its two column
contributions are exactly equal, not independent free signs. -/
theorem common_drop (q : C22ProjectiveRoot) (w : F → ℤ) (a b : Signal)
    (h : ∀ x : F, x ≠ 0 → (w x : ℂ) * a x = b x) (d e : F) :
    readAt q w a d - readAt q w a e = readAt q 1 b d - readAt q 1 b e := by
  unfold readAt
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : x = 0
  · rw [hx,mul_zero,mul_zero,sub_self,sub_self]
  · simp only [Pi.one_apply, Int.cast_one, ← h x hx]
    ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
