module

import Mathlib.Analysis.Complex.Polynomial.Basic
public import Cyc22EraseSegreBefore
public import Mathlib.RingTheory.Nullstellensatz

public section

/- The interior is compared over commutative ℂ-algebras, not only points. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
open scoped BigOperators Classical

variable {S : Type} [CommRing S] [Algebra ℂ S]
variable {q : ℂ}

/-- Weak Nullstellensatz on the actual time-generated algebra.
    The input is an arbitrary proper ideal, not a finite fibre. -/
theorem time_point (d : Plane) (hq : IsPrimitiveRoot q 22)
    (J : Ideal (d.Special q)) (proper : (1 : d.Special q) ∉ J) :
    ∃ p : d.Special q →ₐ[ℂ] ℂ, ∀ x ∈ J, p x = 0 := by
  let π := segreMap (d.F q)
  have gen : Function.Surjective π := d.generated hq
  let K : Ideal TimeWords := Ideal.comap π.toRingHom J
  have ne : K ≠ ⊤ := by
    have bad : (1 : TimeWords) ∉ K := by
      change π 1 ∉ J
      rw [map_one]
      exact proper
    intro e
    exact bad (by rw [e]; simp)
  obtain ⟨M,maxM,le⟩ := Ideal.exists_le_maximal K ne
  obtain ⟨z,hz⟩ := MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton.mp maxM
  let E : TimeWords →ₐ[ℂ] ℂ := MvPolynomial.aeval z
  have kills (P : TimeWords) (hp : π P ∈ J) : E P = 0 := by
    have mem : P ∈ M := le (show P ∈ K from hp)
    rw [hz] at mem
    change ∀ y : G × G → ℂ, y ∈ ({z} : Set (G × G → ℂ)) →
      MvPolynomial.aeval y P = 0 at mem
    exact mem z (by simp)
  let rep (x : d.Special q) := Classical.choose (gen x)
  have section_eq (x : d.Special q) : π (rep x) = x := Classical.choose_spec (gen x)
  let χ (x : d.Special q) := E (rep x)
  have read (P : TimeWords) : χ (π P) = E P := by
    have h := kills (rep (π P) - P) (by rw [map_sub,section_eq,sub_self]; exact J.zero_mem)
    rw [map_sub] at h
    exact sub_eq_zero.mp h
  let p : d.Special q →ₐ[ℂ] ℂ :=
    { toFun := χ
      map_zero' := by rw [← map_zero π,read,map_zero]
      map_one' := by rw [← map_one π,read,map_one]
      map_add' := by
        intro x y
        obtain ⟨P,rfl⟩ := gen x
        obtain ⟨Q,rfl⟩ := gen y
        rw [← map_add,read,read,read,map_add]
      map_mul' := by
        intro x y
        obtain ⟨P,rfl⟩ := gen x
        obtain ⟨Q,rfl⟩ := gen y
        rw [← map_mul,read,read,read,map_mul]
      commutes' := by
        intro a
        rw [← π.commutes,read,E.commutes] }
  refine ⟨p,?_⟩
  intro x hx
  obtain ⟨P,rfl⟩ := gen x
  exact (read P).trans (kills P hx)

/-- The ideal (g) + Ann(g), written without dividing by g. -/
@[expose] def border (g : S) : Ideal S where
  carrier := {x | ∃ y : S, x * g = y * (g * g)}
  zero_mem' := ⟨0,by rw [zero_mul,zero_mul]⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨a,ha⟩ := hx
    obtain ⟨b,hb⟩ := hy
    exact ⟨a+b,by rw [add_mul,ha,hb,add_mul]⟩
  smul_mem' := by
    intro b x hx
    obtain ⟨a,ha⟩ := hx
    refine ⟨b*a,?_⟩
    change b * x * g = b * a * (g * g)
    rw [mul_assoc,ha,mul_assoc]

theorem regular_split (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) (d : Plane) :
    ∃ A : d.Special q, d.common q = A * (d.common q * d.common q) := by
  let g := d.common q
  have unit : (1 : d.Special q) ∈ border g := by
    by_contra proper
    obtain ⟨p,kills⟩ := time_point d hq (border g) proper
    have hp : p g = 0 := kills g ⟨1,(one_mul (g*g)).symm⟩
    obtain ⟨_,_,localize⟩ := isolate hq rad k₀ d p hp
    obtain ⟨a,na,kill⟩ := localize g hp
    exact na (kills a ⟨0,by rw [kill,zero_mul]⟩)
  obtain ⟨A,hA⟩ := unit
  rw [one_mul] at hA
  exact ⟨A,hA⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
end
