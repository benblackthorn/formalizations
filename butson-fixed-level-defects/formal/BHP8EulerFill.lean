module

public import BHP8EulerFrame

public section

/- One full stabilizer circle and one conjugating equivalence suffice.
   The conjugator need not itself lie in the isolated factor. -/
noncomputable section
namespace Butson.EightMoment.Rotation.Circles
variable {c t : ℝ}

/-- The set contains the full circle of first-axis rotations in the given frame. -/
@[expose] def Whole (s : Frame c t) (S : Set (Point → Point)) : Prop :=
  ∀ a b : ℝ, a^2+b^2=1 → s.push (E a b) ∈ S

theorem fill (s : Frame c t) (S : Set (Point → Point))
    (closed : ∀ {g h}, g ∈ S → h ∈ S → g ∘ h ∈ S)
    (full : Whole s S) (J : Point ≃ Point) (ok : Direct c t J)
    (hit : J (s.xyz e) = s.xyz f)
    (conj : ∀ g ∈ S, J ∘ (g ∘ J.symm) ∈ S)
    {G : Point → Point} (h : Direct c t G) : G ∈ S := by
  have front (a b : ℝ) (u : a^2+b^2=1) : s.push (F a b) ∈ S := by
    let H := s.push (F a b)
    let g := J.symm ∘ (H ∘ J)
    have hg : Direct c t g := ok.back.comp ((s.push_proper (properF u)).comp ok)
    have hf : F a b f = f := by simp [F,f]
    have fixed : g (s.xyz e) = s.xyz e := by
      change J.symm (s.push (F a b) (J (s.xyz e))) = s.xyz e
      rw [hit,s.push_at,hf,← hit,Equiv.symm_apply_apply]
    obtain ⟨r,w,unit,equal⟩ := s.around hg fixed
    have hgS : g ∈ S := by rw [equal]; exact full _ _ unit
    have cancel : J ∘ (g ∘ J.symm) = H := by
      funext x
      simp only [g,Function.comp_apply,Equiv.apply_symm_apply]
    simpa only [cancel] using conj g hgS
  obtain ⟨a,b,d,v,u,w,p,q,r,z⟩ := euler (s.pull_proper h)
  have eq : G = s.push (E a b) ∘ (s.push (F d v) ∘ s.push (E u w)) := by
    rw [← s.push_comp,← s.push_comp,← z,s.push_pull]
  rw [eq]
  exact closed (full _ _ p) (closed (front _ _ q) (full _ _ r))

theorem directA (c t r w : ℝ) (h : r^2+(1-c^2)*w^2=1) :
    Direct c t (turnA c t r w) := ⟨unitA c t r w h,orientA c t r w h⟩

theorem directD (c t r w : ℝ) (h : r^2+(1-c^2)*w^2=1) :
    Direct c t (turnD c t r w) := ⟨unitD c t r w h,orientD c t r w h⟩

theorem direct_first (c t : ℝ) : Direct c t (A c t) :=
  directA c t c 1 (by ring)

theorem direct_second (c t : ℝ) : Direct c t (D c t) :=
  directD c t c 1 (by ring)

theorem unturn (c t r w : ℝ) (h : r^2+(1-c^2)*w^2=1) (x : Point) :
    turnA c t r (-w) (turnA c t r w x) = x := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · calc
      _ = x.1+t*x.2.1-(r^2+(1-c^2)*w^2)*t*x.2.1 := by simp only [turnA]; ring
      _ = _ := by rw [h]; ring
  · calc
      _ = (r^2+(1-c^2)*w^2)*x.2.1 := by simp only [turnA]; ring
      _ = _ := by rw [h,one_mul]
  · calc
      _ = (r^2+(1-c^2)*w^2)*x.2.2 := by simp only [turnA]; ring
      _ = _ := by rw [h,one_mul]

/-- Rotation about the first oblique axis with inverse obtained by reversing the sine parameter. -/
@[expose] def roundA (c t r w : ℝ) (h : r^2+(1-c^2)*w^2=1) : Point ≃ Point where
  toFun := turnA c t r w
  invFun := turnA c t r (-w)
  left_inv := unturn c t r w h
  right_inv x := by
    simpa only [neg_neg] using unturn c t r (-w) (by rw [neg_sq,h]) x

end Butson.EightMoment.Rotation.Circles
