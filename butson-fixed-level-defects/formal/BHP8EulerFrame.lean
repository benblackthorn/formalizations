module

public import BHP8EulerGenerate
public import BHP8Oblique

public section

/- The Gram and determinant scales cancel in a conjugation.
   No identification of an oblique axis with a Cartesian one by fiat. -/
noncomputable section
namespace Butson.EightMoment.Rotation.Circles

/-- Preservation of the oblique inner product and oriented volume. -/
structure Direct (c t : ℝ) (G : Point → Point) : Prop where
  /-- The map preserves the specified symmetric bilinear form. -/
  metric : ∀ x y, form c t (G x) (G y) = form c t x y
  /-- Every triple retains its signed volume. -/
  orientation : ∀ x y z, volume (G x) (G y) (G z) = volume x y z

/-- Coordinate change relating the oblique form and volume to their Cartesian versions. -/
structure Frame (c t : ℝ) where
  /-- Bijection from Cartesian to oblique coordinates. -/
  xyz : Point ≃ Point
  /-- Multiplier of the Euclidean dot product. -/
  scale : ℝ
  /-- Scale factor for the signed volume under the change to oblique coordinates. -/
  det : ℝ
  /-- The metric scale is nonzero and cancels in inner-product comparisons. -/
  scale_ne : scale ≠ 0
  /-- The change of coordinates has nonvanishing volume scale. -/
  det_ne : det ≠ 0
  /-- The oblique form in these coordinates is a fixed multiple of the dot product. -/
  metric : ∀ x y, form c t (xyz x) (xyz y) = scale * dot x y
  /-- The signed volume changes by the prescribed determinant. -/
  orientation : ∀ x y z, volume (xyz x) (xyz y) (xyz z) = det * volume x y z

variable {c t : ℝ} {G H : Point → Point}

theorem Direct.comp (h : Direct c t G) (k : Direct c t H) : Direct c t (G ∘ H) :=
  ⟨fun x y => (h.metric _ _).trans (k.metric x y),
   fun x y z => (h.orientation _ _ _).trans (k.orientation x y z)⟩

theorem Direct.back {J : Point ≃ Point} (h : Direct c t J) : Direct c t J.symm := by
  constructor
  · intro x y
    simpa only [Equiv.apply_symm_apply] using (h.metric (J.symm x) (J.symm y)).symm
  · intro x y z
    simpa only [Equiv.apply_symm_apply] using
      (h.orientation (J.symm x) (J.symm y) (J.symm z)).symm

namespace Frame
variable (s : Frame c t)

/-- Express a Cartesian motion in oblique coordinates by conjugation. -/
@[expose] def push (g : Point → Point) (x : Point) : Point := s.xyz (g (s.xyz.symm x))
/-- Express an oblique motion in Cartesian coordinates by inverse conjugation. -/
def pull (g : Point → Point) (x : Point) : Point := s.xyz.symm (g (s.xyz x))

theorem push_at (g : Point → Point) (x : Point) : s.push g (s.xyz x) = s.xyz (g x) := by
  simp only [push,Equiv.symm_apply_apply]

theorem pull_at (g : Point → Point) (x : Point) : s.xyz (s.pull g x) = g (s.xyz x) := by
  simp only [pull,Equiv.apply_symm_apply]

theorem push_pull (g : Point → Point) : s.push (s.pull g) = g := by
  funext x
  simp only [push,pull,Equiv.apply_symm_apply]

theorem push_comp (g h : Point → Point) : s.push (g ∘ h) = s.push g ∘ s.push h := by
  funext x
  simp only [push,Function.comp_apply,Equiv.symm_apply_apply]

theorem pull_proper (h : Direct c t G) : ProperMove (s.pull G) := by
  constructor
  · intro x y
    apply mul_left_cancel₀ s.scale_ne
    rw [← s.metric,← s.metric,s.pull_at,s.pull_at,h.metric]
  · intro x y z
    apply mul_left_cancel₀ s.det_ne
    rw [← s.orientation,← s.orientation,s.pull_at,s.pull_at,s.pull_at,h.orientation]

theorem push_proper (h : ProperMove G) : Direct c t (s.push G) := by
  constructor
  · intro x y
    obtain ⟨x,rfl⟩ := s.xyz.surjective x
    obtain ⟨y,rfl⟩ := s.xyz.surjective y
    rw [s.push_at,s.push_at,s.metric,s.metric,h.metric]
  · intro x y z
    obtain ⟨x,rfl⟩ := s.xyz.surjective x
    obtain ⟨y,rfl⟩ := s.xyz.surjective y
    obtain ⟨z,rfl⟩ := s.xyz.surjective z
    rw [s.push_at,s.push_at,s.push_at,s.orientation,s.orientation,h.orientation]

theorem around (h : Direct c t G) (fixed : G (s.xyz e) = s.xyz e) :
    ∃ a b : ℝ, a^2+b^2=1 ∧ G = s.push (E a b) := by
  have he : s.pull G e = e := by rw [pull,fixed,Equiv.symm_apply_apply]
  obtain ⟨a,b,unit,eq⟩ := stabilizer (s.pull_proper h) he
  exact ⟨a,b,unit,by rw [← eq,s.push_pull]⟩

end Frame
end Butson.EightMoment.Rotation.Circles
