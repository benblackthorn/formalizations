module

public import Cyc22L198MaskGauge

public section

namespace RF.CyclicRootRoles.At22.Literal
open scoped BigOperators Classical
open Cyc22.LengthInterface (Lines roster freqZeros Transversality)
open Cyc22.LengthInterface.Erasure.Moving (u0 radialData)
open Cyc22.LengthInterface.Erasure.Moving.Patch (Choice)
open RF.CyclicRootRoles.At22.FixChart (speed)
noncomputable section
attribute [local irreducible] roster labels
variable {H : Weight} {k : ↥(roster zeta)} {h w a : Vec} {r : Mask}

theorem cut_total (r : Mask) (H : Weight) :
    (∑ m : Mark, if selected r m then H m else 0) =
      (∑ i ∈ r.1, H (.inl i)) + (∑ j ∈ r.2, H (.inr j)) := by
  have l : (Finset.univ.filter fun i : G => selected r (.inl i)) = r.1 := by
    ext i
    rw [Finset.mem_filter]
    exact ⟨fun m => m.2, fun m => ⟨Finset.mem_univ _,m⟩⟩
  have g : (Finset.univ.filter fun j : G => selected r (.inr j)) = r.2 := by
    ext j
    rw [Finset.mem_filter]
    exact ⟨fun m => m.2, fun m => ⟨Finset.mem_univ _,m⟩⟩
  rw [Fintype.sum_sum_type, ← Finset.sum_filter, ← Finset.sum_filter, l, g]

theorem circuit_flat (c : circuitPoint r) : flat r := by
  obtain ⟨x,_,zx,_⟩ := c.2.2.1
  intro m forced
  exact (zx m).mp (forced x fun j t => (zx j).mpr t)

theorem cut_nonzero (good : charged H) (k : ↥(roster zeta)) :
    (∑ i ∈ k.val.1, H (.inl i)) +
      (∑ j ∈ freqZeros k.val.2, H (.inr j)) ≠ 0 := by
  have c : circuitPoint (address k.val) := of_live ((live_address k.val).mp k.property)
  have hit := good.2 _ c.1 (circuit_flat c) c.2.1
  rw [cut_total] at hit
  exact hit

theorem data_at (tr : Transversality zeta) (k : ↥(roster zeta)) :
    ∃ h w a : Vec, radialData zeta k h w a :=
  tr k.val k.property

/- Direction c.μ,c.ν has the opposite sign to the printed speed. -/
/-- Chart with normalization sites certified by the two lines and balanced perturbation. -/
@[expose] def pinChoice (H : Weight) (bal : balanced H)
    (line : Lines zeta k.val.1 k.val.2 h w)
    (i : G) (hi : i ∉ k.val.1) (l : G) (hl : l ∈ k.val.1) :
    Choice zeta k h w where
  L := i
  I := l
  μ := fun x => -H (.inl x)
  ν := fun y => -H (.inr y)
  nzX := (line.2.2.2 i).mpr (Finset.mem_compl.mpr hi)
  nzD := (line.1 l).mpr hl
  balanced := by
    rw [balanced,Fintype.sum_sum_type] at bal
    rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, add_comm, ← neg_add_rev, bal, neg_zero]

theorem same_speed (H : Weight) (bal : balanced H)
    (line : Lines zeta k.val.1 k.val.2 h w)
    (i : G) (hi : i ∉ k.val.1) (l : G) (hl : l ∈ k.val.1) :
    speed (pinChoice (k := k) H bal line i hi l hl) = H := by
  funext m
  rcases m with x | y
  · exact neg_neg (H (.inl x))
  exact neg_neg (H (.inr y))

end
end RF.CyclicRootRoles.At22.Literal
