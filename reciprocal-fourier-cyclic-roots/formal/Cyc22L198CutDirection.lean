module

public import Cyc22L198CutCharge
public import Cyc22L198Reading
public import Cyc22EraseLiveBillGenericInterface

public section

namespace RF.CyclicRootRoles.At22.Literal
open scoped BigOperators Classical
open Cyc22.LengthInterface (Lines roster freqZeros Transversality)
open Cyc22.LengthInterface.Erasure.Moving (u0 radialData)
open Cyc22.LengthInterface.Erasure.Moving.Patch (Choice)
open RF.CyclicRootRoles.At22.FixChart (speed)
noncomputable section
variable {H : Weight} {k : ↥(roster zeta)} {h w a : Vec} {r : Mask}
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior.Spread.Compare

theorem central_total : balanced central := by
  rw [balanced, Fintype.sum_sum_type]
  change (∑ _ : G, (-1 : ℂ)) + (∑ _ : G, (1 : ℂ)) = 0
  rw [Finset.sum_neg_distrib, neg_add_cancel]

theorem central_cut (size : r.1.card = r.2.card) :
    (∑ m : Mark, if selected r m then central m else 0) = 0 := by
  rw [cut_total]
  change (∑ _ ∈ r.1, (-1 : ℂ)) + (∑ _ ∈ r.2, (1 : ℂ)) = 0
  rw [Finset.sum_neg_distrib, Finset.sum_const, Finset.sum_const, size, neg_add_cancel]

theorem charge_from_open (W : Weight) (bal : balanced W)
    (op : MvPolynomial.eval W Audit.discriminant ≠ 0) :
    charged (W - central) := by
  constructor
  · have old := central_total
    rw [balanced] at old bal ⊢
    change (∑ m : Mark, (W m - central m)) = 0
    rw [Finset.sum_sub_distrib, old, bal, sub_zero]
  rintro p ⟨⟨j,hj⟩,⟨l,hl⟩⟩ _ size
  let S : Finset Mark := Finset.univ.filter (selected p)
  have pos : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have proper : S ≠ Finset.univ := by
    intro e
    have t : l ∈ S := e.symm ▸ Finset.mem_univ _
    exact hl (Finset.mem_filter.mp t).2
  have nz := (Audit.discr_iff W).mp op S pos proper
  have z : (∑ m ∈ S, central m) = 0 := by
    rw [show S = Finset.univ.filter (selected p) from rfl, Finset.sum_filter]
    exact central_cut size
  rw [← Finset.sum_filter]
  change (∑ m ∈ S, (W m - central m)) ≠ 0
  rw [Finset.sum_sub_distrib, z, sub_zero]
  exact nz

/- This is a statement about the adopted discriminant, not about
   a smaller prescribed open. The pencil's noncentral test is at 1. -/
/-- Direction from the central weights to the audit weights. -/
abbrev direction : Weight := Audit.anchorWeight - central

theorem direction_good : charged direction :=
  charge_from_open Audit.anchorWeight Audit.anchor_ok.1 Audit.anchor_ok.2

theorem direction_open : pencilMeets Audit.discriminant direction := by
  have at_one : perturb direction 1 = Audit.anchorWeight := by
    funext m
    change central m + 1 * (Audit.anchorWeight m - central m) = Audit.anchorWeight m
    rw [one_mul, add_comm, sub_add_cancel]
  refine ⟨1,one_ne_zero,?_⟩
  rw [at_one]
  exact Audit.anchor_ok.2

end
end RF.CyclicRootRoles.At22.Literal
