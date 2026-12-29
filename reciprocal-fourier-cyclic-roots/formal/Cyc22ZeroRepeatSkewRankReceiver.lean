module

public import Cyc22ZeroRepeatSkewOriginalGauge
public import Cyc22TwelveRank
import Cyc22TwelvePairIndex

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.SkewPositive

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
  (parity residue phase phase_ne sign opp bit bit_zero bit_one opp_ne positive_entry_drop)
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.DoubleIndex
  (fork)
open scoped BigOperators

/-- Sign of an actual normalized row in an actual column: the C/N sign
acts only on minority rows. Comparison uses physical parity, not residue. -/
@[expose] noncomputable def normalizedSign (α β : Fin 2) (i j : Fin 22) : ℂ :=
  if parity i = α then 1 else if parity j = β then 1 else -1

/-- A normalized nonzero dependence on the original ordered labels lifts
to a strict rank drop of the actual minor at the same q. This is the native
rank direction, not a positivity converse or a claim on determinant size. -/
theorem original_rank_drop_of_signed_wave
    (q : C22ProjectiveRoot) (U V : Finset (Fin 22)) (α β : Fin 2) (oR oC scale m : K)
    (r : ↥U → K) (c : ↥V → K)
    (rowRead : ∀ i, residue i.val = oR+scale*r i)
    (colRead : ∀ j, residue j.val = oC+m*c j)
    (a : ↥U → ℂ) (nz : ∃ i, a i ≠ 0)
    (wave : ∀ j, (∑ i : ↥U,
      a i*normalizedSign α β i.val j.val*phase q ((scale*m)*(r i*c j))) = 0) :
    (c22OrderedFourierMinor q U V).rank < U.card := by
  classical
  let g : ↥U → ℂ := fun i => a i *
    ((if parity i.val = α then 1 else bit β)*phase q (-((scale*r i)*oC)))
  apply (positive_entry_drop q U V).mpr
  refine ⟨g,?_,?_⟩
  · obtain ⟨i,hi⟩ := nz
    refine ⟨i,mul_ne_zero hi (mul_ne_zero ?_ (phase_ne q _))⟩
    split_ifs
    · exact one_ne_zero
    · fin_cases β <;> simp [bit_zero,bit_one]
  · intro j
    let col := sign α (parity j.val)*phase q (oR*oC+oR*(m*c j))
    have hterm (i : ↥U) :
        g i*(sign (parity i.val) (parity j.val)*phase q (residue i.val*residue j.val)) =
          col*(a i*normalizedSign α β i.val j.val*phase q ((scale*m)*(r i*c j))) := by
      rw [← Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.entry
        q U V i j]
      rcases fork (parity i.val) α with he | he
      · dsimp [g,normalizedSign,col]
        rw [ite_eq_left he,ite_eq_left he,one_mul,mul_assoc,
          original_major_entry q U V i j α oR oC scale m (r i) (c j) he (rowRead i) (colRead j)]
        ring
      · have neq : parity i.val ≠ α := he.trans_ne (opp_ne α)
        dsimp [g,normalizedSign,col]
        rw [ite_eq_right neq,ite_eq_right neq,mul_assoc,
          original_minor_entry q U V i j α β oR oC scale m (r i) (c j) he (rowRead i) (colRead j)]
        ring
    change (∑ i : ↥U,
      g i*(sign (parity i.val) (parity j.val)*phase q (residue i.val*residue j.val))) = 0
    simp_rw [hterm]
    rw [← Finset.mul_sum,wave j,mul_zero]

end RF.CyclicRootRoles.At22.SkewPositive
