module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Separation.Hausdorff

public section

/- Translate an entire matrix-valued orbit. Membership of one eigenline in
   the projection of the group would not suffice. -/
noncomputable section
namespace BHP9.Packing

variable {G J : Type} [Group G] [Fintype J] [DecidableEq J]

/-- Additive subgroup of parameter shifts realized by a single translating group element. -/
def shifts (A : G →* Matrix J J ℂ) (F : ℝ → Matrix J J ℂ) : AddSubgroup ℝ where
  carrier := {s | ∃ g, ∀ t, A g * F t = F (s+t)}
  zero_mem' := ⟨1, fun t => by rw [map_one,one_mul,zero_add]⟩
  add_mem' := by
    rintro s t ⟨g,hg⟩ ⟨h,hh⟩
    refine ⟨g*h,fun r => ?_⟩
    rw [map_mul,mul_assoc,hh,hg,add_assoc]
  neg_mem' := by
    rintro s ⟨g,hg⟩
    refine ⟨g⁻¹,fun r => ?_⟩
    have ht := hg (-s+r)
    rw [← add_assoc,add_neg_cancel,zero_add] at ht
    rw [← ht,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

theorem mem_shifts (A : G →* Matrix J J ℂ) (F : ℝ → Matrix J J ℂ) (s : ℝ) :
    s ∈ shifts A F ↔ ∃ g, ∀ t, A g * F t = F (s+t) :=
  Iff.rfl

variable [TopologicalSpace G] [CompactSpace G]

theorem all_phases (A : G →* Matrix J J ℂ) (ca : ∀ i j, Continuous fun g => A g i j)
    (F : ℝ → Matrix J J ℂ) (cf : Continuous F) (h0 : F 0 = 1)
    {a b : ℝ} (ha : a ∈ shifts A F) (hb : b ∈ shifts A F) (hi : Irrational (a / b)) :
    ∀ t, ∃ g, A g = F t := by
  have sub : AddSubgroup.closure ({a,b} : Set ℝ) ≤ shifts A F := by
    apply (AddSubgroup.closure_le _).mpr
    intro t ht
    rcases ht with ht | ht
    · exact ht.symm ▸ ha
    · have htb : t = b := ht
      exact htb.symm ▸ hb
  have cm : Continuous fun g => A g := continuous_matrix ca
  have closed : IsClosed (F ⁻¹' Set.range A) :=
    (isCompact_range cm).isClosed.preimage cf
  have incl : (AddSubgroup.closure ({a,b} : Set ℝ) : Set ℝ) ⊆ F ⁻¹' Set.range A := by
    intro t ht
    obtain ⟨g,hg⟩ := sub ht
    have e := hg 0
    rw [h0,mul_one,add_zero] at e
    exact ⟨g,e⟩
  have dense : Dense (AddSubgroup.closure ({a,b} : Set ℝ) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr hi
  have all := closure_minimal incl closed
  rw [dense_iff_closure_eq.mp dense] at all
  exact fun t => all (Set.mem_univ t)

end BHP9.Packing
end
