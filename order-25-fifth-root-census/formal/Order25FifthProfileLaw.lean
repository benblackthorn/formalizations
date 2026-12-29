module

public import Order25FifthProfileChart
public import Order25LinesConfig
import Order25LinesActor
import Order25LinesReach

public section

/- Read the actor in its original direction.
   The moving profile is aligned on the left by a separate output-affine map at each key. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.ProfileData

open scoped Classical
open LegendrePairs.Order25.Lines (ordinary_iff_reach)
open LegendrePairs.Order25.Lines.Orbit (Align Residual point point_eq reach_iff act_point)

theorem residual_iff (π : Directions) (D E : Offsets) :
    Residual π (raw D) (raw E) ↔ strip π D E := by
  constructor
  · rintro ⟨f,j,h,g,r⟩
    refine ⟨f,g,j,h,?_⟩
    intro s k
    change raw E k s = raw D k s + (f s + g k + k*j s + π k s*h k)
    rw [r k s]
    ring
  · rintro ⟨f,g,j,h,r⟩
    refine ⟨f,j,h,g,?_⟩
    intro k s
    change E s k = D s k + f s + k*j s + h k * π k s + g k
    rw [r s k]
    ring

theorem point_read (π : Directions) (D E : Offsets) :
    point (chart π D) = point (chart π E) ↔ strip π D E := by
  rw [point_eq]
  exact ⟨fun e => (residual_iff _ _ _).mp e.2,
    fun h => ⟨Align.refl _,(residual_iff _ _ _).mpr h⟩⟩

theorem classify (π σ : Directions) (D E : Offsets) :
    ordinary (panel π D) (panel σ E) ↔
    ∃ g, aligned (pull g π) σ ∧ strip σ (move g D) E := by
  rw [classes,ordinary_iff_reach,reach_iff]
  apply exists_congr
  intro g
  rw [act_point,point_eq]
  change (Align (pull g π) σ ∧ Residual (pull g π) (raw (move g D)) (raw E)) ↔
    Align (pull g π) σ ∧ strip σ (move g D) E
  constructor
  · rintro ⟨a,r⟩
    exact ⟨a,(residual_iff _ _ _).mp (Residual.rebase r (Align.symm a))⟩
  · rintro ⟨a,r⟩
    exact ⟨a,Residual.rebase ((residual_iff _ _ _).mpr r) a⟩

theorem profile_read (π σ : Directions) :
    sameProfile π σ ↔ ∀ D, ∃ E, ordinary (panel π D) (panel σ E) := by
  constructor
  · rintro ⟨g,a⟩ D
    refine ⟨move g D,(classify _ _ _ _).mpr ⟨g,a,?_⟩⟩
    exact (point_read _ _ _).mp rfl
  · intro h
    obtain ⟨E,e⟩ := h 0
    obtain ⟨g,a,_⟩ := (classify _ _ _ _).mp e
    exact ⟨g,a⟩

end LegendrePairs.Order25.FifthCensus.ProfileData
end
