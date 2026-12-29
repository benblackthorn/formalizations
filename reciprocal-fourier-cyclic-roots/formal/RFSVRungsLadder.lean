module

public import RFSVKoszulRegular
public import RFSVRungsLocalized
public import RFSVRungsVariable

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul

variable {A ι S : Type*} [CommRing A] [Fintype ι] [CommRing S]
  [Algebra (MvPolynomial ι A) S]

/-- The powers belong to a localized ideal; they need not belong to the
global equation ideal. No regularity of any derivative is assumed. -/
theorem translated_ladder (M : Submonoid (MvPolynomial ι A)) [IsLocalization M S]
    (a : A) (p : ι → A) (J : Ideal S)
    (hmark : ∀ i, algebraMap (MvPolynomial ι A) S (translated p i) ∈
      (J ⊔ Ideal.span {algebraMap (MvPolynomial ι A) S (MvPolynomial.C a)}).radical) :
    Nonempty (Ladder J (algebraMap (MvPolynomial ι A) S (MvPolynomial.C a))
      (Fintype.card ι)) := by
  classical
  let q := algebraMap (MvPolynomial ι A) S
  let e := (Fintype.equivFin ι).symm.toEmbedding
  let t : MvPolynomial ι A := MvPolynomial.C a
  choose N hN using fun i => Ideal.mem_radical_iff.mp (hmark i)
  let h := powerWord p e N
  refine ⟨{ I := initialIdeal (q t) (q ∘ h)
            h := q ∘ h
            start := initial_zero _ _
            step := fun k _ => initial_succ _ _ k
            represent := ?_
            regular := ?_ }⟩
  · intro k hk
    have hi : Ideal.span {q t} ≤ initialIdeal (q t) (q ∘ h) k :=
      (Ideal.span_singleton_le_iff_mem _).mpr (initial_contains _ _ k).1
    have hv : (q ∘ h) k ∈ J ⊔ Ideal.span {q t} := by
      change q (powerWord p e N k) ∈ J ⊔ Ideal.span {q t}
      rw [powerWord_at p e N k hk, map_pow]
      exact hN (e ⟨k, hk⟩)
    exact (sup_le_sup (le_refl J) hi) hv
  · intro k hk
    exact local_initial_regular M t h k (prior_regular a p e N k hk)

/-- Genuine parameter injectivity in the quotient of the localized polynomial
ambient ring, including at an isolated special point with nilpotents. -/
theorem local_quotient_regular [IsDomain A] (M : Submonoid (MvPolynomial ι A))
    [IsLocalization M S] (a : A) (ha : a ≠ 0) (p : ι → A) (G : ι → S)
    (hmark : ∀ i, algebraMap (MvPolynomial ι A) S (translated p i) ∈
      (Ideal.span (Set.range G) ⊔
        Ideal.span {algebraMap (MvPolynomial ι A) S (MvPolynomial.C a)}).radical) :
    ∀ y : S ⧸ Ideal.span (Set.range G),
      Ideal.Quotient.mk _ (algebraMap (MvPolynomial ι A) S (MvPolynomial.C a)) * y = 0 →
        y = 0 := by
  obtain ⟨P⟩ := translated_ladder M a p _ hmark
  apply quotient_regular G P
  apply local_regular M
  exact fun x hx => (mul_eq_zero.mp hx).resolve_left (MvPolynomial.C_ne_zero.mpr ha)

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul
