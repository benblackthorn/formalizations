module

public import RFT21KoszulEnlargeInterface
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

public section

/- Comparing the two successive quotients by generator maps.
   No assertion about surjectivity on geometric points is used. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Residual
open Koszul
open scoped Classical

variable {R : Type} [CommRing R]
theorem within (I : Ideal R) (g : R) : I ≤ enlarge I g := by
  intro x hx
  refine ⟨0,?_⟩
  rwa [mul_zero,sub_zero]

theorem extra (I : Ideal R) (g : R) : g ∈ enlarge I g := by
  refine ⟨1,?_⟩
  rw [mul_one,sub_self]
  exact I.zero_mem

theorem bound_last {I J : Ideal R} {g : R} (le : I ≤ J) (h : g ∈ J) :
    enlarge I g ≤ J := by
  intro t ht
  obtain ⟨u,hu⟩ := ht
  have hh : g*u ∈ J := by
    rw [mul_comm]
    exact J.smul_mem _ h
  have add := J.add_mem (le hu) hh
  rwa [sub_add_cancel] at add

variable [Algebra ℂ R]
variable {B : Type} [CommRing B] [Algebra ℂ B]

theorem vanish (I : Ideal R) {u : R} (h : u ∈ I) :
    Ideal.Quotient.mkₐ ℂ I u = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr h

theorem extendHom (I : Ideal R) (a : R →ₐ[ℂ] B) (h : ∀ x ∈ I, a x = 0) :
    ∃ f : R ⧸ I →ₐ[ℂ] B, ∀ x, f (Ideal.Quotient.mkₐ ℂ I x) = a x :=
  ⟨Ideal.Quotient.liftₐ (R₁:=ℂ) I a h,fun _ => rfl⟩

theorem principal (d : R) (a : R →ₐ[ℂ] B) (h : a d = 0) :
    ∀ x ∈ Ideal.span {d}, a x = 0 := by
  have le : Ideal.span {d} ≤ RingHom.ker a.toRingHom := by
    apply Ideal.span_le.mpr
    intro x hx
    have hx' : x = d := hx
    rw [hx']
    exact h
  exact fun _ hx => le hx

theorem cut_equiv (I : Ideal R) (g : R) (E : B ≃ₐ[ℂ] (R ⧸ I))
    (d : B) (hd : E d = Ideal.Quotient.mkₐ ℂ I g) :
    ∃ W : (B ⧸ Ideal.span {d}) ≃ₐ[ℂ] (R ⧸ enlarge I g),
      ∀ x : R, W (Ideal.Quotient.mkₐ ℂ (Ideal.span {d})
        (E.symm (Ideal.Quotient.mkₐ ℂ I x))) = Ideal.Quotient.mkₐ ℂ (enlarge I g) x := by
  let K := enlarge I g
  let q := Ideal.Quotient.mkₐ ℂ I
  let k := Ideal.Quotient.mkₐ ℂ K
  let t := Ideal.Quotient.mkₐ ℂ (Ideal.span {d})
  obtain ⟨a,ha⟩ := extendHom I k (fun _ h => vanish K (within I g h))
  have annihilate : (a.comp E.toAlgHom) d = 0 := by
    change a (E d) = 0
    rw [hd,ha]
    exact vanish K (extra I g)
  obtain ⟨f,hf⟩ := extendHom (Ideal.span {d}) (a.comp E.toAlgHom) (principal d _ annihilate)
  have formula (x : R) : f (t (E.symm (q x))) = k x := by
    change f (Ideal.Quotient.mkₐ ℂ (Ideal.span {d}) (E.symm (q x))) = _
    rw [hf]
    change a (E (E.symm (q x))) = _
    rw [E.apply_symm_apply]
    exact ha x
  let r := t.comp (E.symm.toAlgHom.comp q)
  have kill : K ≤ RingHom.ker r.toRingHom := by
    apply bound_last
    · intro x hx
      change t (E.symm (Ideal.Quotient.mkₐ ℂ I x)) = 0
      rw [vanish I hx,map_zero,map_zero]
    · change t (E.symm (Ideal.Quotient.mkₐ ℂ I g)) = 0
      rw [← hd,E.symm_apply_apply]
      exact vanish _ (Ideal.subset_span (show d ∈ ({d} : Set B) from rfl))
  obtain ⟨b,hb⟩ := extendHom K r (fun _ hx => kill hx)
  have fb : f.comp b = AlgHom.id ℂ (R ⧸ K) := by
    apply AlgHom.ext
    intro y
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective (R₁:=ℂ) K y
    change f (b (Ideal.Quotient.mkₐ ℂ K x)) = _
    rw [hb]
    exact formula x
  have bf : b.comp f = AlgHom.id ℂ (B ⧸ Ideal.span {d}) := by
    apply AlgHom.ext
    intro y
    obtain ⟨u,rfl⟩ := Ideal.Quotient.mkₐ_surjective (R₁:=ℂ) (Ideal.span {d}) y
    obtain ⟨x,hx⟩ := Ideal.Quotient.mkₐ_surjective (R₁:=ℂ) I (E u)
    have back : E.symm (q x) = u := (congrArg E.symm hx).trans (E.symm_apply_apply u)
    change b (f (t u)) = t u
    rw [← back,formula]
    exact hb x
  exact ⟨AlgEquiv.ofAlgHom f b fb bf,formula⟩

end Residual
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
