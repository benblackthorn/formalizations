module

public import Cyc22EraseSegreSpan

public section

/- The interior is compared over commutative ℂ-algebras, not only points. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
open scoped BigOperators Classical
open SegreFamily

variable {q : ℂ} {d : Plane}
variable {S : Type} [CommRing S]

/-- Annihilator ideal of the specified ring element. -/
@[expose] def annihilates (x : S) : Ideal S where
  carrier := {a | a*x = 0}
  zero_mem' := zero_mul x
  add_mem' := by
    intro a b ha hb
    change a*x = 0 at ha
    change b*x = 0 at hb
    change (a+b)*x = 0
    rw [add_mul,ha,hb,zero_add]
  smul_mem' := by
    intro a b hb
    change b*x = 0 at hb
    change a*b*x = 0
    rw [mul_assoc,hb,mul_zero]

/-- A killed element can be detected on one of the actual ordered
    marks, not on the reduced support of the entire algebra. -/
theorem detect (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) (pts : ↥(roster q) → d.Special q →ₐ[ℂ] ℂ)
    (marked : ∀ k, SegreRead (d.F q) k (pts k))
    (x : d.Special q) (hx : x ≠ 0)
    (kill : ∃ n : ℕ, d.common q ^ n * x = 0) :
    ∃ k, pts k x ≠ 0 := by
  have proper : (1 : d.Special q) ∉ annihilates x := by
    intro h
    change 1*x = 0 at h
    exact hx ((one_mul x).symm.trans h)
  obtain ⟨p,hp⟩ := time_point d hq (annihilates x) proper
  obtain ⟨n,hn⟩ := kill
  have off : p (d.common q) = 0 := by
    by_contra nz
    have h := hp (d.common q ^ n) hn
    rw [map_pow] at h
    exact pow_ne_zero n nz h
  obtain ⟨k,seen,localize⟩ := isolate hq rad k₀ d p off
  have eqn := same_point (d.generated hq) (d.section_one q) seen (marked k)
  refine ⟨k,?_⟩
  intro zero
  have dead : p x = 0 := by rw [eqn]; exact zero
  obtain ⟨a,na,ha⟩ := localize x dead
  exact na (hp a ha)

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
end
