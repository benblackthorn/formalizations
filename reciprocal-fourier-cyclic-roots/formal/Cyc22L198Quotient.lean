module

public import Cyc22L198Forms

public section

/- Only the elementary polynomial quotient property is needed.
   Statements below apply to arbitrary complex algebras, not just points. -/
namespace RF.CyclicRootRoles.At22.CompareAtlas
open scoped Classical
noncomputable section
variable {ι R : Type} [CommRing R] [Algebra ℂ R]

/-- Image of a chart variable in the quotient by a specified ideal. -/
def slot (J : Ideal (MvPolynomial ι ℂ)) (i : ι) : MvPolynomial ι ℂ ⧸ J :=
  Ideal.Quotient.mkₐ ℂ J (MvPolynomial.X i)

theorem killed (J : Ideal (MvPolynomial ι ℂ)) (p : MvPolynomial ι ℂ) (hp : p ∈ J) :
    MvPolynomial.aeval (slot J) p = 0 := by
  have e : MvPolynomial.aeval (slot J) = Ideal.Quotient.mkₐ ℂ J := by
    apply MvPolynomial.algHom_ext
    intro i
    exact MvPolynomial.aeval_X (slot J) i
  rw [e, Ideal.Quotient.mkₐ_eq_mk]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hp

theorem extend_slot (S : Set (MvPolynomial ι ℂ)) (v : ι → R)
    (h : ∀ p ∈ S, MvPolynomial.aeval v p = 0) :
    ∃ f : (MvPolynomial ι ℂ ⧸ Ideal.span S) →ₐ[ℂ] R, ∀ i, f (slot (Ideal.span S) i) = v i := by
  let ev : MvPolynomial ι ℂ →ₐ[ℂ] R := MvPolynomial.aeval v
  have inc : Ideal.span S ≤ RingHom.ker ev.toRingHom := by
    apply Ideal.span_le.mpr
    intro p hp
    exact RingHom.mem_ker.mpr (h p hp)
  have vanish : ∀ p ∈ Ideal.span S, ev p = 0 :=
    fun _ hp => RingHom.mem_ker.mp (inc hp)
  refine ⟨Ideal.Quotient.liftₐ _ ev vanish, ?_⟩
  intro i
  have e := Ideal.Quotient.liftₐ_comp (Ideal.span S) ev vanish
  have t := DFunLike.congr_fun e (MvPolynomial.X i)
  exact t.trans (MvPolynomial.aeval_X v i)

theorem on_slots (J : Ideal (MvPolynomial ι ℂ)) (f g : (MvPolynomial ι ℂ ⧸ J) →ₐ[ℂ] R)
    (h : ∀ i, f (slot J i) = g (slot J i)) : f = g := by
  apply Ideal.Quotient.algHom_ext (R₁ := ℂ)
  apply MvPolynomial.algHom_ext
  exact h

end
end RF.CyclicRootRoles.At22.CompareAtlas
