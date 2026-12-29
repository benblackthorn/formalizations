module

public import RFT41C14TrimRows

public section

/- A two-sided map on the actual labelled coordinate algebras.
   The only nontrivial slot in either composite is X₀. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Chirp.Isolate.Trim
open RF.T41.RootSlots
open CyclicLocalizationFragment.LogChart

variable {q : ℂ}

/-- Map to the reduced algebra by inserting one at the missing time slot. -/
@[expose] def down (r : reduced (central 14 q) (0 : Key) indets = test q indets) :
    Carrier q →ₐ[ℂ] TimeZero 14 q :=
  Ideal.Quotient.liftₐ (R₁ := ℂ) (relations q)
    (MvPolynomial.aeval (put (tuple41 q))) (insert_zero r)

/-- Map to the isolation algebra by retaining the reduced variables. -/
@[expose] def up (r : reduced (central 14 q) (0 : Key) indets = test q indets) :
    TimeZero 14 q →ₐ[ℂ] Carrier q :=
  Ideal.Quotient.liftₐ (R₁ := ℂ) (ideal41 q)
    (MvPolynomial.aeval (slot q ∘ retain)) (forget_zero r)

theorem down_slot (r : reduced (central 14 q) (0 : Key) indets = test q indets)
    (i : Slot) : down r (slot q i) = put (tuple41 q) i := by
  change MvPolynomial.aeval (put (tuple41 q)) (MvPolynomial.X i : Polys) = _
  rw [MvPolynomial.aeval_X]

theorem up_slot (r : reduced (central 14 q) (0 : Key) indets = test q indets)
    (i : Variables) : up r (tuple41 q i) = slot q (retain i) := by
  change MvPolynomial.aeval (slot q ∘ retain) (MvPolynomial.X i : Free) = _
  rw [MvPolynomial.aeval_X]; rfl

private theorem by_slots {J R : Type} [CommRing R] [Algebra ℂ R]
    (I : Ideal (MvPolynomial J ℂ))
    (f g : (MvPolynomial J ℂ ⧸ I) →ₐ[ℂ] R)
    (h : ∀ i, f (Ideal.Quotient.mkₐ ℂ I (MvPolynomial.X i)) =
      g (Ideal.Quotient.mkₐ ℂ I (MvPolynomial.X i))) : f = g := by
  let π := Ideal.Quotient.mkₐ ℂ I
  apply AlgHom.ext
  intro a
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective (R₁ := ℂ) I a
  change f (π p) = g (π p)
  induction p using MvPolynomial.induction_on with
  | C b =>
    change f (π (algebraMap ℂ (MvPolynomial J ℂ) b)) =
      g (π (algebraMap ℂ (MvPolynomial J ℂ) b))
    rw [π.commutes,f.commutes,g.commutes]
  | add a b ha hb =>
    rw [map_add π,map_add f,map_add g,ha,hb]
  | mul_X a i ha =>
    rw [map_mul π,map_mul f,map_mul g,ha]
    exact congrArg (fun c => g (π a) * c) (h i)

theorem down_up (r : reduced (central 14 q) (0 : Key) indets = test q indets) :
    (down r).comp (up r) = AlgHom.id ℂ (TimeZero 14 q) := by
  apply by_slots (ideal41 q)
  intro i
  change down r (up r (tuple41 q i)) = tuple41 q i
  rw [up_slot,down_slot]
  exact congrFun (retain_put (tuple41 q)) i

theorem up_down (r : reduced (central 14 q) (0 : Key) indets = test q indets) :
    (up r).comp (down r) = AlgHom.id ℂ (Carrier q) := by
  apply by_slots (relations q)
  intro i
  have h : up r ∘ tuple41 q = slot q ∘ retain := funext (up_slot r)
  have a : slot q (.inl 0) = 1 := (universal q).anchor
  change up r (down r (slot q i)) = slot q i
  rw [down_slot]
  change (up r ∘ put (tuple41 q)) i = slot q i
  rw [put_map,h,put_retain (slot q) a]

end RF.T41.Fourteen.PhysicalLength.Chirp.Isolate.Trim
