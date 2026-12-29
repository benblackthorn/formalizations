module

public import Cyc22ErasePatch

public section

/- All rows survive in every receiving complex algebra.
   In particular the two gauges remain equations, not merely
   point values. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch
open scoped BigOperators Classical

variable {q : ℂ} {k : ↥(roster q)} {h w a : G → ℂ}
variable {R : Type} [CommRing R] [Algebra ℂ R]

variable {c : Choice q k h w} (φ : After c →ₐ[ℂ] R)

/-- Polynomial evaluation obtained by composing the patch projection and the ambient map. -/
abbrev P (φ : After c →ₐ[ℂ] R) := φ.comp (intoAfter c)
/-- Image of a patch time coordinate in the target ring. -/
abbrev rx (φ : After c →ₐ[ℂ] R) (i : G) := φ (coord c (.time i))
/-- Image of a patch time dependence coordinate in the target ring. -/
abbrev rd (φ : After c →ₐ[ℂ] R) (i : G) := φ (coord c (.first i))
/-- Image of a patch frequency dependence coordinate in the target ring. -/
abbrev ru (φ : After c →ₐ[ℂ] R) (j : G) := φ (coord c (.second j))

theorem zero_rel (i : Row) : P φ (equation c i) = 0 := by
  change φ (intoAfter c (equation c i)) = 0
  rw [killed,map_zero]

theorem normalized : rx φ c.L = algebraMap ℂ R (wave q w c.L) := by
  have e := zero_rel φ .normalize
  rw [equation,map_sub,sub_eq_zero,scalar,(P φ).commutes] at e
  exact e

theorem normalizedD : rd φ c.I = algebraMap ℂ R (h c.I) := by
  have e := zero_rel φ .conormal
  rw [equation,map_sub,sub_eq_zero,scalar,(P φ).commutes] at e
  exact e

theorem own_row (i : G) :
    rx φ i * rd φ i = φ (radial c) * (1 + φ (base c)*algebraMap ℂ R (c.μ i)) := by
  have e := zero_rel φ (.time i)
  simp only [equation,map_sub,sub_eq_zero,map_mul,map_add,map_one,scalar,(P φ).commutes] at e
  exact e

theorem other_row (j : G) :
    fwd q (rx φ) j * ru φ j =
      φ (radial c) * (-1 + φ (base c)*algebraMap ℂ R (c.ν j)) := by
  have e := zero_rel φ (.freq j)
  simp only [equation,map_sub,sub_eq_zero,map_mul,map_add,map_neg,map_one,scalar,
    (P φ).commutes] at e
  have z := congrFun (fwd_map (P φ) q (fun i => varAt (.time i))) j
  change P φ (fwd q (fun i => varAt (.time i)) j) = fwd q (rx φ) j at z
  rw [z] at e
  exact e

theorem opposite_row (i : G) : rd φ i + dual q (ru φ) i = 0 := by
  have e := zero_rel φ (.annihilate i)
  simp only [equation,map_add,dual,map_sum,map_mul,(P φ).commutes] at e
  exact e

end Cyc22.LengthInterface.Erasure.Moving.Patch
end
