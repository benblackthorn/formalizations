module

public import Cyc22L198Graph
public import Mathlib.RingTheory.Localization.Away.Basic

public section

namespace RF.CyclicRootRoles.At22
noncomputable section

/-- Keep the original saturated graph ideal, then specialize to e.
This is not the special fibre at zero unless e is zero. -/
abbrev FixedGraphIdeal (h : Weight) (i : G) (m : Mark) (e : ℂ) : Ideal Ambient :=
  graphClosure h i m ⊔ Ideal.span ({epsVar - MvPolynomial.C e} : Set Ambient)

/-- Coordinate ring of the graph at a fixed parameter. -/
abbrev FixedGraphRing (h : Weight) (i : G) (m : Mark) (e : ℂ) :=
  Ambient ⧸ FixedGraphIdeal h i m e

/-- The overlap with the critical chart requires the original product
and time-zero coordinate to be units. -/
abbrev FixedGraphOpenWord (h : Weight) (i : G) (m : Mark) (e : ℂ) :
    FixedGraphRing h i m e :=
  Ideal.Quotient.mk (FixedGraphIdeal h i m e) (gVar * position 0)

/-- Localization of the fixed graph at its specified open factor. -/
abbrev FixedGraphOpen (h : Weight) (i : G) (m : Mark) (e : ℂ) :=
  Localization (Submonoid.powers (FixedGraphOpenWord h i m e))

/-- In the original critical time-zero chart retain precisely the unit
needed to return to the original primal pivot i. -/
abbrev CriticalOverlapWord (w : Weight) (i : G) : Fibre w :=
  Ideal.Quotient.mk (criticalIdeal w) (xVar i)

/-- Localization of the critical chart on the overlap with a graph patch. -/
abbrev CriticalOverlap (w : Weight) (i : G) :=
  Localization (Submonoid.powers (CriticalOverlapWord w i))

section Universal
variable {R B S : Type*} [CommRing R] [Algebra ℂ R] [CommRing B] [Algebra ℂ B]
  (J : Ideal R) (f : R) [CommRing S] [Algebra ℂ S] [Algebra (R ⧸ J) S]
  [IsScalarTower ℂ (R ⧸ J) S] [loc : IsLocalization.Away (Ideal.Quotient.mk J f) S]

/-- A map from the localized quotient is precisely a map killing the
presentation ideal and making the indicated polynomial a unit. -/
def localizedPresentationHom :
    (S →ₐ[ℂ] B) ≃ {F : R →ₐ[ℂ] B // J ≤ RingHom.ker F.toRingHom ∧ IsUnit (F f)} := by
  let q : R →ₐ[ℂ] R ⧸ J := Ideal.Quotient.mkₐ ℂ J
  let j : R ⧸ J →ₐ[ℂ] S := IsScalarTower.toAlgHom ℂ (R ⧸ J) S
  let w : R ⧸ J := q f
  let : IsLocalization.Away w S := loc
  refine
    { toFun := fun F => ⟨F.comp (j.comp q), ?_, ?_⟩
      invFun := fun F => ?_
      left_inv := ?_
      right_inv := ?_ }
  · intro u hu
    change F (j (q u)) = 0
    rw [show q u = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hu, map_zero, map_zero]
  · change IsUnit (F (algebraMap (R ⧸ J) S w))
    exact (IsLocalization.Away.algebraMap_isUnit (S := S) w).map F.toRingHom.toMonoidHom
  · let Fq : R ⧸ J →ₐ[ℂ] B := Ideal.Quotient.liftₐ J F.val fun u hu => F.property.1 hu
    have read : Fq.comp q = F.val := Ideal.Quotient.liftₐ_comp J _ _
    have unit : IsUnit (Fq w) := by
      rw [show Fq w = F.val f from AlgHom.congr_fun read f]
      exact F.property.2
    exact IsLocalization.Away.liftAlgHom w unit
  · intro F
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers w)
    apply RingHom.ext
    intro u
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ J u
    simp [q, j]
    rfl
  · intro F
    apply Subtype.ext
    apply AlgHom.ext
    intro p
    simp [q, j]
    rfl

end Universal

/-- The graph-side universal map on the fixed noncentral overlap. -/
@[expose] def fixedGraphTestHom {B : Type*} [CommRing B] [Algebra ℂ B]
    (h : Weight) (i : G) (m : Mark) (e : ℂ) :
    (FixedGraphOpen h i m e →ₐ[ℂ] B) ≃
      {F : Ambient →ₐ[ℂ] B //
        FixedGraphIdeal h i m e ≤ RingHom.ker F.toRingHom ∧ IsUnit (F (gVar * position 0))} :=
  localizedPresentationHom (FixedGraphIdeal h i m e) (gVar * position 0)

/-- The critical-side universal map on the same original overlap. -/
@[expose] def criticalOverlapTestHom {B : Type*} [CommRing B] [Algebra ℂ B]
    (w : Weight) (i : G) :
    (CriticalOverlap w i →ₐ[ℂ] B) ≃
      {F : Chart →ₐ[ℂ] B // criticalIdeal w ≤ RingHom.ker F.toRingHom ∧ IsUnit (F (xVar i))} :=
  localizedPresentationHom (criticalIdeal w) (xVar i)

/-- The test map reads the original polynomial at its localized quotient image. -/
theorem fixedGraphTestHom_read {B : Type*} [CommRing B] [Algebra ℂ B]
    (h : Weight) (i : G) (m : Mark) (e : ℂ)
    (F : FixedGraphOpen h i m e →ₐ[ℂ] B) (P : Ambient) :
    (fixedGraphTestHom h i m e F).val P =
      F (algebraMap (FixedGraphRing h i m e) (FixedGraphOpen h i m e)
        (Ideal.Quotient.mk (FixedGraphIdeal h i m e) P)) := by rfl

/-- The critical overlap reads the original polynomial at the same quotient image. -/
theorem criticalOverlapTestHom_read {B : Type*} [CommRing B] [Algebra ℂ B]
    (w : Weight) (i : G) (F : CriticalOverlap w i →ₐ[ℂ] B) (P : Chart) :
    (criticalOverlapTestHom w i F).val P =
      F (algebraMap (Fibre w) (CriticalOverlap w i)
        (Ideal.Quotient.mk (criticalIdeal w) P)) := by rfl

end
end RF.CyclicRootRoles.At22
