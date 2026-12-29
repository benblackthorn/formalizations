module

public import Order25GapPairOriginalDomain
import Order25SpectrumFiniteStep

public section

/- The exact ordered characteristic polynomial is transported to a tagged row
   map. No five-cycle or dimension hypothesis. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity

open General (Rays advance toll endRay H letter ordered)
open Spectral (Grid Mat unroll action)
open LegendrePairs.Order25.Lines (tone tone_sub tone_add)
open scoped ComplexConjugate

/-- Advance to the source block and its incoming frequency in the primary Fourier action. -/
@[expose]
def along (P : Rays) (i : Grid) : Grid :=
  let c := advance P i.1 i.2
  (c,endRay P i.1 c)

/-- The exponent of the step multiplier is minus the mixed phase difference. -/
@[expose]
def charge (P : Rays) (T : PhaseTable) (i : Grid) : F :=
  -(toll T i.1 (advance P i.1 i.2))

/-- A matrix with one fifth-root weight per row, at the successor Fourier site. -/
def routed (P : Rays) (T : PhaseTable) : Mat :=
  Matrix.of fun i j => if j=along P i then tone (charge P T i) else 0

theorem apply_at (P : Rays) (T : PhaseTable) (x : Spectral.Vector) (i : Grid) :
    action (routed P T) x i = tone (charge P T i) * x (along P i) := by
  change (∑ j, routed P T i j * x j) = _
  rw [Finset.sum_eq_single (along P i)]
  · simp [routed]
  · intro j _ ne
    simp [routed,ne]
  · simp

theorem advance_at (P : Rays) (T : PhaseTable) (i : Grid) (N : Mat) (j : Grid) :
    (routed P T * N) i j = tone (charge P T i) * N (along P i) j := by
  rw [Matrix.mul_apply]
  exact apply_at P T (fun k => N k j) i

theorem on_grid (P : Rays) (T : PhaseTable) (x : Spectral.Vector) :
    unroll (action (angular phase (letter P T) 1) x) =
      actOn (H P T) (unroll x) := by
  let D := letter P T
  have cell (i j : Grid) : angular phase (letter P T) 1 i j =
      rectangle (H P T) i.1 i.2 j.1 j.2 := by
    rw [positive_angle]
    change (25:ℂ)⁻¹ * tone (1 *
      (D i.1 j.2 + D j.1 i.2 - D i.1 i.2 - D j.1 j.2)) =
      tone (D i.1 j.2) * tone (D j.1 i.2) *
        conj (tone (D i.1 i.2) * tone (D j.1 j.2)) / 25
    have angle : D i.1 j.2 + D j.1 i.2 - D i.1 i.2 - D j.1 j.2 =
        (D i.1 j.2 + D j.1 i.2) - (D i.1 i.2 + D j.1 j.2) := by ring
    rw [one_mul,angle,tone_sub,tone_add,tone_add,div_eq_mul_inv]
    exact mul_comm _ _
  apply Matrix.ext
  intro i j
  change (∑ y : Grid, angular phase (letter P T) 1 (i,j) y * x y) = _
  simp only [cell]
  rw [Fintype.sum_prod_type]; rfl

/-- Relabel a mode table as a vector indexed by pairs of block and frequency. -/
def flatten : Modes ≃ₗ[ℂ] Spectral.Vector where
  toFun x i := x i.1 i.2
  invFun x a p := x (a,p)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Express a vector of entry velocities in blockwise Fourier coordinates. -/
def transform : Spectral.Vector ≃ₗ[ℂ] Spectral.Vector :=
  unroll.trans (frame.symm.trans flatten)

theorem physical (P : Rays) (T : PhaseTable) :
    (angular phase (letter P T) 1).charpoly = (routed P T).charpoly := by
  apply Spectral.transfer _ _ transform
  intro x
  have h := ordered P T (pack (unroll x))
  rw [unpack_pack] at h
  funext i
  rw [apply_at]
  change pack (unroll (action (angular phase (letter P T) 1) x)) i.1 i.2 = _
  rw [on_grid,h,pack_unpack]
  have packet := General.step_on_ray P T (pack (unroll x)) i.1 (advance P i.1 i.2)
  rw [General.start_next] at packet
  exact packet

theorem fifth_on_grid {P : Rays} {T : PhaseTable}
    (spectrum : (angular phase (letter P T) 1).charpoly = fourier) : routed P T ^ 5 = 1 :=
  fifth (fun i => ⟨charge P T i,along P i,advance_at P T i⟩)
    ((physical P T).symm.trans spectrum)

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.FourierRigidity
end
