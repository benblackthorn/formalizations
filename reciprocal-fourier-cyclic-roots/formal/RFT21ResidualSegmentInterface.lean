module

public import RFT21ResidualIdealsInterface
public import RFT21KoszulRelativeInterface

public section

/- Exact sequence on representatives. Multiplication by the second
   factor is linear, not an algebra map from the first quotient. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Residual
open Koszul
open scoped BigOperators Classical

variable {R : Type} [CommRing R]
variable [Algebra ℂ R]

/-- Complex algebra projection modulo the chosen ideal. -/
abbrev q (I : Ideal R) : R →ₐ[ℂ] R ⧸ I := Ideal.Quotient.mkₐ ℂ I

theorem through (I J : Ideal R) (y : R) (ok : ∀ t ∈ I, y*t ∈ J) :
    ∃ f : (R ⧸ I) →ₗ[ℂ] (R ⧸ J), ∀ t, f (q I t) = q J (y*t) := by
  have onto : Function.Surjective (q I) := Ideal.Quotient.mkₐ_surjective (R₁:=ℂ) I
  let lift := fun z => Classical.choose (onto z)
  let fn := fun z => q J (y * lift z)
  have at_q (t : R) : fn (q I t) = q J (y*t) := by
    have a : q I (lift (q I t)) = q I t := Classical.choose_spec (onto (q I t))
    have b : lift (q I t) - t ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change q I (lift (q I t) - t) = 0
      rw [map_sub,a,sub_self]
    have c : q J (y * (lift (q I t) - t)) = 0 := vanish J (ok _ b)
    rw [mul_sub,map_sub,sub_eq_zero] at c
    exact c
  let f : (R ⧸ I) →ₗ[ℂ] (R ⧸ J) :=
    { toFun := fn
      map_add' := by
        intro u v
        obtain ⟨a,rfl⟩ := onto u
        obtain ⟨b,rfl⟩ := onto v
        rw [← map_add,at_q,at_q,at_q,mul_add,map_add]
      map_smul' := by
        intro a u
        obtain ⟨t,rfl⟩ := onto u
        change fn (a • q I t) = a • fn (q I t)
        rw [← map_smul,at_q,at_q,Algebra.smul_def,mul_left_comm,map_mul,(q J).commutes,
          Algebra.smul_def] }
  exact ⟨f,at_q⟩

omit [Algebra ℂ R] in
theorem cancel_second {I : Ideal R} {x y : R}
    (h : RegularAt I (x*y)) (t : R) :
    y*t ∈ enlarge I (x*y) ↔ t ∈ enlarge I x := by
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨u,h _ ?_⟩
    rw [show x*y*(t-x*u) = x*(y*t-x*y*u) by ring]
    exact I.smul_mem x hu
  · rintro ⟨u,hu⟩
    refine ⟨u,?_⟩
    rw [show y*t-x*y*u = y*(t-x*u) by ring]
    exact I.smul_mem y hu

theorem segment (I : Ideal R) (x y : R) (h : RegularAt I (x*y)) :
    ∃ f : (R ⧸ enlarge I x) →ₗ[ℂ] (R ⧸ enlarge I (x*y)),
    ∃ p : (R ⧸ enlarge I (x*y)) →ₗ[ℂ] (R ⧸ enlarge I y),
      (∀ t, f (q (enlarge I x) t) = q (enlarge I (x*y)) (y*t)) ∧
      (∀ t, p (q (enlarge I (x*y)) t) = q (enlarge I y) t) ∧
      Function.Injective f ∧ Function.Surjective p ∧
      (∀ z, p z = 0 ↔ ∃ v, f v = z) := by
  let L := enlarge I x
  let K := enlarge I (x*y)
  let U := enlarge I y
  obtain ⟨f,hf⟩ := through L K y (fun t ht => (cancel_second h t).mpr ht)
  have le : K ≤ U := bound_last (within I y) (U.smul_mem x (extra I y))
  obtain ⟨p,hp⟩ := extendHom K (q U) (fun _ ht => vanish U (le ht))
  have read (t : R) : p.toLinearMap (q K t) = q U t := hp t
  refine ⟨f,p.toLinearMap,hf,read,?_,?_,?_⟩
  · intro a b hab
    obtain ⟨t,ht⟩ := Ideal.Quotient.mkₐ_surjective (R₁:=ℂ) L (a-b)
    change q L t = a-b at ht
    have z : q K (y*t) = 0 := by rw [← hf,ht,map_sub,hab,sub_self]
    have m := (cancel_second h t).mp (Ideal.Quotient.eq_zero_iff_mem.mp z)
    exact sub_eq_zero.mp (ht.symm.trans (vanish L m))
  · intro z
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mkₐ_surjective (R₁:=ℂ) U z
    exact ⟨q K t,read t⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨t,ht⟩ := Ideal.Quotient.mkₐ_surjective (R₁:=ℂ) K z
      change q K t = z at ht
      have m : q U t = 0 := (read t).symm.trans (by rw [ht]; exact hz)
      obtain ⟨u,hu⟩ : t ∈ enlarge I y := Ideal.Quotient.eq_zero_iff_mem.mp m
      have r : q K (t-y*u) = 0 := vanish K (within I _ hu)
      rw [map_sub,sub_eq_zero] at r
      exact ⟨q L u,(hf u).trans (r.symm.trans ht)⟩
    · rintro ⟨v,rfl⟩
      obtain ⟨t,rfl⟩ := Ideal.Quotient.mkₐ_surjective (R₁:=ℂ) L v
      change p.toLinearMap (f (q L t)) = 0
      rw [hf,read]
      apply vanish
      exact ⟨t,by rw [sub_self]; exact I.zero_mem⟩

end Residual
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
