module

public import Cyc22L198WindowInterface

public section

/- Rescale the whole covector and the common product together.
   The time vector and deformation parameter are not rescaled. -/
namespace RF.CyclicRootRoles.At22.Overlap
open scoped BigOperators Classical
noncomputable section
variable {T U : Type} [CommRing T] [CommRing U]
variable (f : Ambient →+* T) (d : T)

/-- Variable assignment scaling the radial and reciprocal coordinates together. -/
@[expose] def scaledVar : MovingSlot → T
  | none => f epsVar
  | some none => d * f gVar
  | some (some (.inl i)) => f (position i)
  | some (some (.inr m)) => d * f (reciprocal m)

/-- Polynomial homomorphism defined by the scaled variable assignment. -/
@[expose] def scale : Ambient →+* T :=
  MvPolynomial.eval₂Hom (f.comp MvPolynomial.C) (scaledVar f d)

theorem scale_C (a : ℂ) : scale f d (MvPolynomial.C a) = f (MvPolynomial.C a) :=
  MvPolynomial.eval₂Hom_C (f.comp MvPolynomial.C) (scaledVar f d) a

theorem scale_X (i : MovingSlot) : scale f d (MvPolynomial.X i) = scaledVar f d i :=
  MvPolynomial.eval₂_X (f.comp MvPolynomial.C) (scaledVar f d) i

theorem scale_eps : scale f d epsVar = f epsVar :=
  scale_X f d none

theorem scale_g : scale f d gVar = d * f gVar :=
  scale_X f d (some none)

theorem scale_x (i : G) : scale f d (position i) = f (position i) :=
  scale_X f d (some (some (.inl i)))

theorem scale_c (m : Mark) : scale f d (reciprocal m) = d * f (reciprocal m) :=
  scale_X f d (some (some (.inr m)))

theorem twice (b : T) (hb : b*d = 1) : scale (scale f d) b = f := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [scale_C, scale_C]
  intro i
  cases i with
  | none => exact (scale_eps (scale f d) b).trans (scale_eps f d)
  | some t =>
    cases t with
    | none =>
      change scale (scale f d) b gVar = f gVar
      rw [scale_g, scale_g, ← mul_assoc, hb, one_mul]
    | some j =>
      rcases j with i | m
      · exact (scale_x (scale f d) b i).trans (scale_x f d i)
      change scale (scale f d) b (reciprocal m) = f (reciprocal m)
      rw [scale_c, scale_c, ← mul_assoc, hb, one_mul]

theorem post (g : T →+* U) :
    g.comp (scale f d) = scale (g.comp f) (g d) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, scale_C]
  intro i
  cases i with
  | none => simp only [RingHom.comp_apply, scale_X, scaledVar]
  | some t =>
    cases t with
    | none => simp only [RingHom.comp_apply, scale_X, scaledVar, map_mul]
    | some j =>
      rcases j with i | m <;> simp only [RingHom.comp_apply, scale_X, scaledVar, map_mul]

theorem scale_form (m : Mark) : scale f d (movingForm m) = f (movingForm m) := by
  simp only [movingForm, map_sum, map_mul, scale_C, scale_x]

theorem scale_weight (h : Weight) (m : Mark) :
    scale f d (movingWeight h m) = f (movingWeight h m) := by
  simp only [movingWeight, map_add, map_mul, scale_C, scale_eps]

end
end RF.CyclicRootRoles.At22.Overlap
