module

public import RFT41LogZero
public import RFT41C14TrimSlots

public section

/- The two checks are equalities in the free 41-variable polynomial
   ring, not evaluations on solutions. All other equations are read off. -/
noncomputable section
namespace RF.T41.Fourteen.PhysicalLength.Chirp.Isolate.Trim
open RF.T41.RootSlots
open CyclicLocalizationFragment.LogChart

/-- Polynomial ring on the reduced order-fourteen variables. -/
abbrev Free := Raw ℂ (Rest (0 : Key)) Site
/-- Indeterminates of the reduced order-fourteen presentation. -/
abbrev indets : Chart14 Free := vars ℂ (Rest (0 : Key)) Site
/-- Reduced central ideal after elimination of time zero. -/
abbrev ideal41 (q : ℂ) : Ideal Free := reducedIdeal (central 14 q) (0 : Key)
/-- Projection of the reduced polynomial ring to its quotient. -/
abbrev projection (q : ℂ) : Free →ₐ[ℂ] TimeZero 14 q :=
  Ideal.Quotient.mkₐ ℂ (ideal41 q)
/-- Universal assignment in the reduced central quotient. -/
@[expose] def tuple41 (q : ℂ) : Chart14 (TimeZero 14 q) := projection q ∘ indets

variable {q : ℂ}

theorem ideal_eq (r : reduced (central 14 q) (0 : Key) indets = test q indets) :
    ideal41 q = Ideal.span (Set.range (test q indets)) := by
  change Ideal.span (Set.range (reduced (central 14 q) (0 : Key) indets)) = _
  rw [r]

theorem zero41 (r : reduced (central 14 q) (0 : Key) indets = test q indets)
    (k : Tests) : test q (tuple41 q) k = 0 := by
  rw [tuple41,← test_map]
  change Ideal.Quotient.mk (ideal41 q) (test q indets k) = 0
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [ideal_eq r]
  exact Ideal.subset_span ⟨k,rfl⟩

theorem insert_zero (r : reduced (central 14 q) (0 : Key) indets = test q indets) :
    ∀ a : Polys, a ∈ relations q → MvPolynomial.aeval (put (tuple41 q)) a = 0 := by
  let f : Polys →ₐ[ℂ] TimeZero 14 q := MvPolynomial.aeval (put (tuple41 q))
  have sub : relations q ≤ RingHom.ker f.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨k,rfl⟩
    change f (rows q MvPolynomial.X k) = 0
    have at_vars : f ∘ MvPolynomial.X = put (tuple41 q) := by
      funext i
      simp only [Function.comp_apply,f,MvPolynomial.aeval_X]
    rw [rows_map,at_vars]
    exact (test_iff q (tuple41 q)).mp (zero41 r) k
  exact fun _ ha => sub ha

theorem forget_zero (r : reduced (central 14 q) (0 : Key) indets = test q indets) :
    ∀ a : Free, a ∈ ideal41 q → MvPolynomial.aeval (slot q ∘ retain) a = 0 := by
  let f : Free →ₐ[ℂ] Carrier q := MvPolynomial.aeval (slot q ∘ retain)
  have sub : ideal41 q ≤ RingHom.ker f.toRingHom := by
    rw [ideal_eq r]
    apply Ideal.span_le.mpr
    rintro _ ⟨k,rfl⟩
    change f (test q indets k) = 0
    have at_vars : f ∘ indets = slot q ∘ retain := by
      funext i
      simp only [Function.comp_apply,f,indets,vars,MvPolynomial.aeval_X]
    rw [test_map,at_vars]
    exact test_on_slot q k
  exact fun _ ha => sub ha

end RF.T41.Fourteen.PhysicalLength.Chirp.Isolate.Trim
