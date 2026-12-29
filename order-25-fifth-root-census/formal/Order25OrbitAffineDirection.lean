module

public import Order25OrbitAffineCharacter
public import Order25OrbitAffineLine
import Order25OrbitAffineNormalize

public section

/- Start with a literal translation of the projective row set. No
   cycle ordering, unit-speed parametrization or free action is input. -/
namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine

/-- Subtract the exponent at the origin of each row to choose its projective representative. -/
@[expose]
def based (A : Table) (i j : Site) : Five := A i j - A i origin

/-- A nonzero translation of distinct dephased rows with a chosen nonzero coordinate. -/
structure Direction (A : Table) where
  /-- The increment added to each row after subtracting its value at the origin. -/
  P : Vec
  /-- A column where the translation increment is nonzero. -/
  e : Site
  nz : P e ≠ 0
  sep : Function.Injective (fun i => cls (A i))
  step : ∀ i, ∃ k, ∀ j, based A k j = based A i j + P j

theorem direction_of {A : Table} (full : Full A) (live : HasTranslation A) :
    Nonempty (Direction A) := by
  obtain ⟨v,ne,stable⟩ := live
  have coord : ∃ e : Site, v e-v origin ≠ 0 := by
    apply Classical.byContradiction
    intro no
    apply ne
    apply (class_zero v origin).mpr
    intro j
    apply Classical.byContradiction
    exact fun h => no ⟨j,h⟩
  obtain ⟨e,nz⟩ := coord
  refine ⟨⟨fun j => v j-v origin,e,nz,full_sep full,?_⟩⟩
  intro i
  obtain ⟨k,hk⟩ := (stable (cls (moved A v i))).mp ⟨i,rfl⟩
  refine ⟨k,?_⟩
  intro j
  have eq := (class_at (A k) (moved A v i) origin).mp hk j
  unfold moved at eq
  unfold based
  rw [eq]
  ring

namespace Direction
variable {A : Table} (d : Direction A)

/-- The dephased row set contains the translate of row i by u times the increment. -/
def Route (i : Site) (u : Five) : Prop :=
  ∃ k, ∀ j, based A k j = based A i j + u*d.P j

theorem route (i : Site) (u : Five) : d.Route i u := by
  have bump (a : Five) (h : d.Route i a) : d.Route i (a+1) := by
    obtain ⟨k,e⟩ := h
    obtain ⟨l,f⟩ := d.step k
    refine ⟨l,?_⟩
    intro j
    rw [f j,e j]
    ring
  have zero : d.Route i 0 := ⟨i,by intro j; ring⟩
  have one : d.Route i 1 := by simpa only [zero_add] using bump 0 zero
  have two := bump 1 one
  have three := bump (1+1) two
  have four := bump (1+1+1) three
  rcases (show ∀ t : Five, t=0 ∨ t=1 ∨ t=1+1 ∨ t=1+1+1 ∨ t=1+1+1+1
    by decide) u with h|h|h|h|h
  · rw [h]; exact zero
  · rw [h]; exact one
  · rw [h]; exact two
  · rw [h]; exact three
  · rw [h]; exact four

/-- Select the row reached from i by adding u times the increment. -/
noncomputable def jump (i : Site) (u : Five) : Site := Classical.choose (d.route i u)

theorem travel (i : Site) (u : Five) (j : Site) :
    based A (d.jump i u) j = based A i j + u*d.P j :=
  Classical.choose_spec (d.route i u) j

theorem jump_zero (i : Site) : d.jump i 0 = i := by
  apply d.sep
  apply (class_at _ _ origin).mpr
  intro j
  change based A (d.jump i 0) j = based A i j
  rw [d.travel,zero_mul,add_zero]

theorem jump_add (i : Site) (u v : Five) :
    d.jump (d.jump i u) v = d.jump i (u+v) := by
  apply d.sep
  apply (class_at _ _ origin).mpr
  intro j
  change based A (d.jump (d.jump i u) v) j = based A (d.jump i (u+v)) j
  rw [d.travel,d.travel,d.travel]
  ring

/-- The dephased entry at e divided by the increment there, using the cube for inversion. -/
def height (i : Site) : Five := d.P d.e ^ 3 * based A i d.e

theorem height_jump (i : Site) (u : Five) : d.height (d.jump i u) = d.height i + u := by
  unfold height
  rw [d.travel]
  calc
    _ = d.P d.e ^ 3 * based A i d.e + u*(d.P d.e * d.P d.e ^ 3) := by ring
    _ = _ := by rw [inv5 _ d.nz,mul_one]

end Direction
end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
