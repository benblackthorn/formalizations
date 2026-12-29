module

public import Cyc22ErasePoints
public import Cyc22EraseObstruction
public import Mathlib.Algebra.Module.Submodule.Basic

public section

/- Under the actual principal-open, closed-point and separation
   checks, a correct length is equivalent to the full boundary
   condition. A strict underestimate has a first-layer witness. -/
namespace Cyc22.LengthInterface.Erasure.Scheme
open scoped BigOperators Classical
noncomputable section

variable {S C : Type} [CommRing S] [Algebra ℂ S] [CommRing C] [Algebra ℂ C]
variable {ι : Type} {r : S →ₐ[ℂ] C} {g : S} {p : ι → S →ₐ[ℂ] ℂ}

variable [Module.Finite ℂ S] [Fintype ι]

theorem boundary_of_joint (loc : Principal r g) (sep : Function.Injective p)
    (closed : ∀ i, p i g = 0) (joint : Function.Injective (readAll r p)) :
    Boundary g p := by
  refine ⟨sep,closed,?_,?_⟩
  · intro J hg proper
    by_contra no
    have pick (i : ι) :
        ∃ t ∈ J, r t = 0 ∧ ∀ j, p j t = if j = i then 1 else 0 := by
      have someX : ∃ x ∈ J, p i x ≠ 0 := by
        by_contra none
        apply no
        exact ⟨i,fun x hx => Classical.byContradiction fun ne => none ⟨x,hx,ne⟩⟩
      obtain ⟨x,hx,nz⟩ := someX
      obtain ⟨a,ra,pa⟩ := point_supported loc.onto loc.unit sep closed i
      refine ⟨((p i x)⁻¹ • a) * x,J.mul_mem_left _ hx,?_,?_⟩
      · rw [map_mul,map_smul,ra,smul_zero,zero_mul]
      · intro j
        rw [map_mul,map_smul,pa j,smul_eq_mul]
        by_cases e : j = i
        · subst j
          rw [ite_eq_left rfl,mul_one,inv_mul_cancel₀ nz]
        · rw [ite_eq_right e,mul_zero,zero_mul]
    let t : ι → S := fun i => Classical.choose (pick i)
    have good (i : ι) : t i ∈ J ∧ r (t i) = 0 ∧ ∀ j, p j (t i) =
        if j = i then 1 else 0 := Classical.choose_spec (pick i)
    obtain ⟨d,hd⟩ := loc.unit
    obtain ⟨b,hb⟩ := loc.onto d
    have eqn : b*g + ∑ i, t i = 1 := by
      apply joint
      apply read_eq.mpr
      constructor
      · have z : (∑ i, r (t i)) = 0 := Finset.sum_eq_zero fun i _ => (good i).2.1
        rw [map_add,map_mul,hb,hd,map_sum,z,add_zero,map_one]
      · intro j
        have one : (∑ i, p j (t i)) = 1 := by
          have rule (i : ι) : p j (t i) = if j = i then 1 else 0 := (good i).2.2 j
          simp [rule]
        rw [map_add,map_mul,closed j,mul_zero,zero_add,map_sum,one,map_one]
    apply proper
    rw [← eqn]
    exact J.add_mem (J.mul_mem_left _ hg) (J.sum_mem fun i _ => (good i).1)
  · intro i x hx
    obtain ⟨a,ra,pa⟩ := point_supported loc.onto loc.unit sep closed i
    refine ⟨a,by rw [pa i,ite_eq_left rfl]; exact one_ne_zero,?_⟩
    apply joint
    rw [map_zero,read_zero]
    refine ⟨by rw [map_mul,ra,zero_mul],?_⟩
    intro j
    rw [map_mul,pa j]
    by_cases e : j = i
    · subst j
      rw [hx,mul_zero]
    · rw [ite_eq_right e,zero_mul]

end
end Cyc22.LengthInterface.Erasure.Scheme
