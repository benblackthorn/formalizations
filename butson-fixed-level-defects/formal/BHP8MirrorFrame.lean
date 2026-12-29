module

public import BHP8FirstFrame

public section

/- Swap the first two axes AND reverse the third. The two generator
   circles then have the same scalar phase and different fixed axes. -/
noncomputable section
namespace Butson.EightMoment.Rotation.Circles.First

/-- Exchange the first two axes and reverse the third to preserve orientation. -/
@[expose] def swap (x : Point) : Point := (x.2.1,x.1,-x.2.2)
theorem twice (x : Point) : swap (swap x) = x := by simp [swap]
/-- The axis exchange as its own inverse change of coordinates. -/
@[expose] def exchange : Point ≃ Point := ⟨swap,swap,twice,twice⟩

theorem direct (c t : ℝ) : Direct c t swap := by
  constructor
  · intro x y
    simp only [form,swap]
    ring
  · intro x y z
    simp only [volume,swap]
    ring

/-- Frame obtained by exchanging the two oblique axes and reversing the transverse coordinate. -/
@[expose] def mirror : Frame (-2/3) (-1/5) where
  xyz := chart.xyz.trans exchange
  scale := chart.scale
  det := chart.det
  scale_ne := chart.scale_ne
  det_ne := chart.det_ne
  metric x y := ((direct (-2/3) (-1/5)).metric (chart.xyz x) (chart.xyz y)).trans (chart.metric x y)
  orientation x y z :=
    ((direct (-2/3) (-1/5)).orientation (chart.xyz x) (chart.xyz y) (chart.xyz z)).trans
      (chart.orientation x y z)

theorem mirror_pole : mirror.xyz e = e := by
  change swap (chart.xyz e) = e
  rw [poles.1]
  simp [swap,e,f]

theorem other_letter : A (-2/3) (-1/5) = mirror.push (E (-2/3) s) := by
  funext x
  change A (-2/3) (-1/5) x = swap (chart.push (E (-2/3) s) (swap x))
  rw [← letter]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [A,D,turnA,turnD,swap] <;> ring

theorem pivot_mem (S : Set (Point → Point)) (full : Whole mirror S) :
    (pivot : Point → Point) ∈ S ∧ (pivot.symm : Point → Point) ∈ S := by
  have g : Direct (-2/3) (-1/5) pivot := directA (-2/3) (-1/5) (-1/24) w first_quadrature.1
  have p : pivot (mirror.xyz e) = mirror.xyz e := by
    rw [mirror_pole]
    exact (fixed_axes (-2/3) (-1/5) (-1/24) w).1
  have q : pivot.symm (mirror.xyz e) = mirror.xyz e := by
    apply pivot.injective
    rw [Equiv.apply_symm_apply,p]
  constructor
  · obtain ⟨a,b,u,h⟩ := mirror.around g p
    rw [h]
    exact full a b u
  · obtain ⟨a,b,u,h⟩ := mirror.around g.back q
    rw [h]
    exact full a b u

theorem both (S : Set (Point → Point))
    (closed : ∀ {g h}, g ∈ S → h ∈ S → g ∘ h ∈ S)
    (one : Whole chart S) (two : Whole mirror S)
    {G : Point → Point} (h : Direct (-2/3) (-1/5) G) : G ∈ S := by
  obtain ⟨p,q⟩ := pivot_mem S two
  exact generate S closed one (fun _ hg => closed p (closed hg q)) h

end Butson.EightMoment.Rotation.Circles.First
