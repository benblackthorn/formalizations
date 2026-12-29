module

public import Cyc22PaleyBandSixCubicColumns
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Cubic

theorem enter {P N : Keys} {k : F}
    (hp : tripleAt k P) (hn : tripleAt k N) (hd : P ≠ N) :
    pack P N ∈ columns :=
  Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,pack_at.mpr ⟨hp,hn,hd⟩⟩

theorem y_sum (k : F) {l : F} (hl : l ≠ 0) : (∑ x ∈ Y k l, x) = 3*(k+3*l) := by
  have he : Y k l = arcs k l {1,2,6} := by simp [Y,arcs]
  rw [he,arcs,Finset.sum_image (affine_inj k hl).injOn,
    Finset.sum_add_distrib,Finset.sum_const,← Finset.sum_mul,
    show ({1,2,6} : Keys).card = 3 by decide,
    show (∑ i ∈ ({1,2,6} : Keys), i) = 9 by decide,nsmul_eq_mul]
  ring

theorem old_parent (r : RowLabel) : rowMask r ∈ columns := by
  obtain ⟨k,i⟩ := r
  obtain ⟨hp,hn,hu⟩ := row_sizes k (step_ne i)
  change pack (X k (step i)) (Y k (step i)) ∈ columns
  refine enter ⟨hp,x_first k (step_ne i)⟩ ⟨hn,y_sum k (step_ne i)⟩ ?_
  intro hh
  rw [hh,Finset.union_self] at hu
  omega

theorem centred_three (k : F) (i : Fin 5) : tripleAt k (fourTriple k i) := by
  refine ⟨by rw [four_triple_size],?_⟩
  rw [fourTriple,Finset.sum_insert (four_outside k i),four_pair_sum]
  ring

theorem old_odd (r : Heart) : heart r ∈ columns := by
  obtain ⟨k,t⟩ := r
  refine enter (centred_three k t.val.1) (centred_three k t.val.2) ?_
  exact fun h => t.property (four_triple_unique h)

/-- Previously listed masks excluded from the cubic column selection. -/
@[expose] def oldColumns := Finset.univ.image rowMask ∪ Finset.univ.image heart

theorem old_in : oldColumns ⊆ columns := by
  intro V h
  rcases Finset.mem_union.mp h with h|h
  · obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp h
    exact old_parent r
  · obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp h
    exact old_odd r

end Cubic

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
