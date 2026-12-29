module

public import RFSVKoszulCoordinates

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul

variable {R E α : Type*} [CommRing R] [AddCommGroup E] [Module R E] [Fintype α]

/-- A step of regular-element descent. Neither a cycle in a quotient nor its
primitive is assumed to have a lift that is a cycle over the ambient ring. -/
theorem descend_boundary (b : Module.Basis α R E) (D : E →ₗ[R] E)
    (hD : ∀ a, D (D a) = 0) {I : Ideal R} {h : R} {z w : E}
    (hreg : ∀ a : R, h * a ∈ I → a ∈ I)
    (hw : Invisible I (h • z - D w))
    (hb : ∃ a, Invisible (Ideal.span {h} ⊔ I) (w - D a)) :
    ∃ y, Invisible I (z - D y) := by
  obtain ⟨a, ha⟩ := hb
  obtain ⟨y, hy⟩ := ha.divide b
  have hd := hy.map D
  rw [map_sub, map_sub, hD, sub_zero, map_smul] at hd
  have hh := hw.add hd
  rw [sub_add_sub_cancel, ← smul_sub] at hh
  exact ⟨y, hh.cancel hreg⟩

/-- The zero-degree step uses the same division, followed by a scalar test. -/
theorem descend_scalar (b : Module.Basis α R E) (D : E →ₗ[R] E)
    (hD : ∀ a, D (D a) = 0) (L : E →ₗ[R] R) {t x : R} {z : E}
    (ht : ∀ a : R, t * a = 0 → a = 0) (hz : L (D z) = t * x)
    (hb : ∃ a, Invisible (Ideal.span {t}) (z - D a)) :
    ∃ y, L (D y) = x := by
  obtain ⟨a, ha⟩ := hb
  have ha' : Invisible (Ideal.span {t} ⊔ (⊥ : Ideal R)) (z - D a) := ha.mono le_sup_left
  obtain ⟨y, hy⟩ := ha'.divide b
  have he := hy.test (L.comp D)
  simp only [LinearMap.comp_apply, map_sub, map_smul, hD, map_zero, sub_zero, hz,
    smul_eq_mul, Ideal.mem_bot] at he
  rw [← mul_sub] at he
  exact ⟨y, (sub_eq_zero.mp (ht _ he)).symm⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul
