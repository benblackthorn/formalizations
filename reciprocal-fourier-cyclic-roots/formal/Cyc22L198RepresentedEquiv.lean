module

public import Cyc22L198LocalizedPresentation

public section

namespace RF.CyclicRootRoles.At22
noncomputable section
universe u

/-- A two-sided natural correspondence of test-algebra maps determines
an algebra equivalence of the two representing rings. -/
def representedEquiv
    (R S : Type u) [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (read : ∀ (A : Type u) [CommRing A] [Algebra ℂ A], (R →ₐ[ℂ] A) ≃ (S →ₐ[ℂ] A))
    (natural : ∀ (A B : Type u) [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
      (k : A →ₐ[ℂ] B) (f : R →ₐ[ℂ] A),
      read B (k.comp f) = k.comp (read A f)) :
    R ≃ₐ[ℂ] S := by
  let toS : R →ₐ[ℂ] S := (read S).symm (AlgHom.id ℂ S)
  let toR : S →ₐ[ℂ] R := read R (AlgHom.id ℂ R)
  have hs : read S toS = AlgHom.id ℂ S := (read S).apply_symm_apply _
  have left : toR.comp toS = AlgHom.id ℂ R := by
    apply (read R).injective
    calc
      _ = toR.comp (read S toS) := natural S R toR toS
      _ = read R (AlgHom.id ℂ R) := by rw [hs, AlgHom.comp_id]
  have right : toS.comp toR = AlgHom.id ℂ S := by
    have n := natural R S toS (AlgHom.id ℂ R)
    rw [AlgHom.comp_id, hs] at n
    exact n.symm
  exact AlgEquiv.ofAlgHom toS toR right left

/-- Read the inverse representing map at the same test-algebra point. -/
theorem representedEquiv_read
    (R S : Type u) [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (read : ∀ (A : Type u) [CommRing A] [Algebra ℂ A], (R →ₐ[ℂ] A) ≃ (S →ₐ[ℂ] A))
    (natural : ∀ (A B : Type u) [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
      (k : A →ₐ[ℂ] B) (f : R →ₐ[ℂ] A),
      read B (k.comp f) = k.comp (read A f))
    {A : Type u} [CommRing A] [Algebra ℂ A] (F : R →ₐ[ℂ] A) :
    F.comp (representedEquiv R S read natural).symm.toAlgHom = read A F := by
  have n := natural R A F (AlgHom.id ℂ R)
  rw [AlgHom.comp_id] at n
  exact n.symm

/-- The final fixed-mark gluing step. The actual normalized-coordinate
transport supplies read and its naturality, not the quotient definitions. -/
def fixedMarkedOpenEquiv
    (h : Weight) (i : G) (m : Mark) (e : ℂ)
    (read : ∀ (A : Type) [CommRing A] [Algebra ℂ A],
      (FixedGraphOpen h i m e →ₐ[ℂ] A) ≃
      (CriticalOverlap (perturb h e) i →ₐ[ℂ] A))
    (natural : ∀ (A B : Type) [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
      (k : A →ₐ[ℂ] B) (f : FixedGraphOpen h i m e →ₐ[ℂ] A),
      read B (k.comp f) = k.comp (read A f)) :
    FixedGraphOpen h i m e ≃ₐ[ℂ] CriticalOverlap (perturb h e) i :=
  representedEquiv _ _ read natural

/-- The same fixed graph mark is retained by the representing map. -/
theorem fixedMarkedOpenEquiv_read
    (h : Weight) (i : G) (m : Mark) (e : ℂ)
    (read : ∀ (A : Type) [CommRing A] [Algebra ℂ A],
      (FixedGraphOpen h i m e →ₐ[ℂ] A) ≃
      (CriticalOverlap (perturb h e) i →ₐ[ℂ] A))
    (natural : ∀ (A B : Type) [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
      (k : A →ₐ[ℂ] B) (f : FixedGraphOpen h i m e →ₐ[ℂ] A),
      read B (k.comp f) = k.comp (read A f))
    {A : Type} [CommRing A] [Algebra ℂ A] (F : FixedGraphOpen h i m e →ₐ[ℂ] A) :
    F.comp (fixedMarkedOpenEquiv h i m e read natural).symm.toAlgHom = read A F :=
  representedEquiv_read _ _ read natural F

end
end RF.CyclicRootRoles.At22
