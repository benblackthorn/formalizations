module

public import BHP8EulerFrame

public section

/- Convert any actual oriented frame into ordered columns. Directness
   is not replaced by a new linearity hypothesis on its equivalence. -/
noncomputable section
namespace Butson.EightMoment.Rotation.Circles.Frame

private theorem distribute (x a b d y z : Point) :
    volume (x.1 • a + x.2.1 • b + x.2.2 • d) y z =
      x.1 * volume a y z + x.2.1 * volume b y z + x.2.2 * volume d y z := by
  change volume
    (x.1*a.1 + x.2.1*b.1 + x.2.2*d.1,
     x.1*a.2.1 + x.2.1*b.2.1 + x.2.2*d.2.1,
     x.1*a.2.2 + x.2.1*b.2.2 + x.2.2*d.2.2) y z = _
  unfold volume
  ring

theorem expansion {c t : ℝ} (s : Frame c t) (x : Point) :
    s.xyz x = x.1 • s.xyz e + x.2.1 • s.xyz f + x.2.2 • s.xyz j := by
  let y := x.1 • s.xyz e + x.2.1 • s.xyz f + x.2.2 • s.xyz j
  have read (a b : Point) : volume (s.xyz x) a b = volume y a b := by
    obtain ⟨p,rfl⟩ := s.xyz.surjective a
    obtain ⟨q,rfl⟩ := s.xyz.surjective b
    unfold y
    rw [distribute,s.orientation,s.orientation,s.orientation,s.orientation]
    simp only [volume,e,f,j]
    ring
  change s.xyz x = y
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simpa [volume,f,j] using read f j
  · simpa [volume,j,e] using read j e
  · simpa [volume,e,f] using read e f

end Butson.EightMoment.Rotation.Circles.Frame
