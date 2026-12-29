module

public import BHT4QuarticRotation
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.NumberTheory.Cyclotomic.Gal

/- The base field is Mathlib's CyclotomicField 5 ℚ. The argument fixes
   neither a complex embedding nor a common splitting field. -/
namespace BHP3CRT.Cubic.Quintic

section Generation

variable {K : Type*} [Field K] {z x y : K} {i : ℚ →+* K}

/-- The element is a rational combination of the first four powers starting with one. -/
private def Word (i : ℚ →+* K) (z x : K) : Prop :=
  ∃ a b c d : ℚ, x = i a + i b*z + i c*z^2 + i d*z^3

private theorem plus (hx : Word i z x) (hy : Word i z y) : Word i z (x+y) := by
  obtain ⟨a,b,c,d,rfl⟩ := hx
  obtain ⟨p,q,r,s,rfl⟩ := hy
  refine ⟨a+p,b+q,c+r,d+s,?_⟩
  simp only [map_add]
  ring

private theorem scale (q : ℚ) (hx : Word i z x) : Word i z (i q*x) := by
  obtain ⟨a,b,c,d,rfl⟩ := hx
  refine ⟨q*a,q*b,q*c,q*d,?_⟩
  simp only [map_mul]
  ring

private theorem shift (h : phi z = 0) (hx : Word i z x) : Word i z (x*z) := by
  obtain ⟨a,b,c,d,rfl⟩ := hx
  refine ⟨-d,a-d,b-d,c-d,?_⟩
  calc
    _ = i (-d) + i (a-d)*z + i (b-d)*z^2 + i (c-d)*z^3 + i d*phi z := by
      unfold phi
      simp only [map_neg, map_sub]
      ring
    _ = _ := by rw [h, mul_zero, add_zero]

private theorem times (h : phi z = 0) (hx : Word i z x) (hy : Word i z y) :
    Word i z (x*y) := by
  obtain ⟨a,b,c,d,rfl⟩ := hx
  have h1 := shift h hy
  have h2 := shift h h1
  have h3 := shift h h2
  have eq : (i a + i b*z + i c*z^2 + i d*z^3)*y =
      i a*y + i b*(y*z) + i c*(y*z*z) + i d*(y*z*z*z) := by ring
  rw [eq]
  exact plus (plus (plus (scale a hy) (scale b h1)) (scale c h2)) (scale d h3)

public theorem generated [CharZero K] [Algebra ℚ K] [IsCyclotomicExtension {5} ℚ K]
    (pr : IsPrimitiveRoot z 5) (h : phi z = 0) : FourTerm (Rat.castHom K) z := by
  intro t
  have ht : t ∈ Algebra.adjoin ℚ ({z} : Set K) := by
    rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := ℚ) pr]
    simp
  refine Algebra.adjoin_induction (R := ℚ) (A := K) (s := ({z} : Set K))
    (p := fun u _ => Word (Rat.castHom K) z u) ?_ ?_ ?_ ?_ ht
  · intro u hu
    have eu : u = z := Set.mem_singleton_iff.mp hu
    exact ⟨0,1,0,0,by simp [eu]⟩
  · intro q
    have hi : algebraMap ℚ K = Rat.castHom K := Subsingleton.elim _ _
    rw [hi]
    exact ⟨q,0,0,0,by simp⟩
  · intro u v _ _ hu hv
    exact plus hu hv
  · intro u v _ _ hu hv
    exact times h hu hv

end Generation

/-- The field of fifth roots of unity over the rationals. -/
public abbrev Q5 := CyclotomicField 5 ℚ

public theorem cyclotomic : IsCyclotomicExtension {5} ℚ Q5 :=
  CyclotomicField.isCyclotomicExtension 5 ℚ

attribute [local instance] cyclotomic

/-- Chosen primitive fifth root in the cyclotomic field. -/
@[expose] public noncomputable def z : Q5 :=
  IsCyclotomicExtension.zeta 5 ℚ Q5

public theorem primitive : IsPrimitiveRoot z 5 :=
  IsCyclotomicExtension.zeta_spec 5 ℚ Q5

public theorem fifth : z^5 = 1 :=
  IsCyclotomicExtension.zeta_pow 5 ℚ Q5

public theorem equation : phi z = 0 := by
  have eq : (z-1)*phi z = 0 := by
    calc
      _ = z^5-1 := by unfold phi; ring
      _ = 0 := by rw [fifth, sub_self]
  exact (mul_eq_zero.mp eq).resolve_left
    (fun e => primitive.ne_one (by decide) (sub_eq_zero.mp e))

public theorem primitive_sq : IsPrimitiveRoot (z^2) 5 :=
  primitive.pow_of_coprime 2 (by decide)

public theorem cyclotomic_irred : Irreducible (Polynomial.cyclotomic 5 ℚ) :=
  Polynomial.cyclotomic.irreducible_rat (by decide)

/-- Cyclotomic automorphism carrying the primitive fifth root to its square. -/
@[expose] public noncomputable def rotation : Q5 ≃+* Q5 :=
  (IsCyclotomicExtension.fromZetaAut primitive_sq cyclotomic_irred : Q5 ≃ₐ[ℚ] Q5)

public theorem rotates : rotation z = z^2 := by
  unfold rotation
  rw [AlgEquiv.coe_toRingEquiv]
  exact IsCyclotomicExtension.fromZetaAut_spec primitive_sq cyclotomic_irred

public theorem four : FourTerm (Rat.castHom Q5) z :=
  generated primitive equation

end BHP3CRT.Cubic.Quintic
