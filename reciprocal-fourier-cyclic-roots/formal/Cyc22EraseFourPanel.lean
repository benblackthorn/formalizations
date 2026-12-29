module

public import Cyc22EraseFourCumulants

public section

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
open scoped BigOperators Classical
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.Frame
open Recover Short Schur
open Sound (F wave wave_add)
open Polynomial

/-- Four field points representing the base and three selected indices. -/
@[expose] def labels (v j l c : Key) : Points F :=
  ⟨(v.val:F),(j.val:F),(l.val:F),(c.val:F)⟩
/-- Zero followed by three exponent residues in the field. -/
@[expose] def exps (m n r : ℕ) : Points F := ⟨0,(m:F),(n:F),(r:F)⟩

theorem labels_node (v j l c i : Key) :
    (labels v j l c).node i = ((slot j l c i).val:F) := by
  simp only [Points.node,labels,slot]
  split
  · rfl
  · split <;> rfl

theorem at_power (m n r : ℕ) (v j l c : Key) (k : ℕ) (h : k ≠ 0) :
    plate (R:=F) m n r v j l c k = nodePair (labels v j l c) (exps m n r) k := by
  apply Prod.ext
  · funext i
    simp only [plate,atoms,nodePair,Points.jump,labels_node]
    rfl
  · funext i
    simp only [plate,atoms,nodePair,Points.jump]
    change (slot m n r i : F)^k = (slot m n r i : F)^k - 0^k
    rw [zero_pow h,sub_zero]

theorem read_labels (m n r : ℕ) (v j l c : Key) :
    digits F m n r v j l c = limbs (nodePair (labels v j l c) (exps m n r)) := by
  have u := at_power m n r v j l c
  simp only [digits,limbs,u 1 (by decide),u 2 (by decide),u 3 (by decide),
    u 4 (by decide),u 5 (by decide),u 6 (by decide)]

/-- Field points of the left exponents with initial zero. -/
@[expose] def L (x y z : Key) := exps (left x) (left y) (left z)
/-- Field points of the right exponents with initial zero. -/
@[expose] def R (x y z : Key) := exps (right x) (right y) (right z)

theorem agree (x : Key) : (left x:F) + (right x:F) = 2 :=
  (by decide : ∀ k : Key, (left k:F) + (right k:F) = 2) x

theorem split_sum (x y z : Key) : (L x y z).sum + (R x y z).sum = 6 := by
  unfold L R Points.sum exps
  calc
    _ = ((left x:F) + (right x:F)) + ((left y:F) + (right y:F)) +
      ((left z:F) + (right z:F)) := by ring
    _ = _ := by rw [agree,agree,agree]; ring

/-- Squared normalization factor times the two Vandermonde products. -/
@[expose] def leader (h i : Points F) := (density F)^2*h.vand*i.vand
/-- Product of the Vandermonde factors of two exponent quadruples. -/
@[expose] def shares (a b : Points F) := a.vand*b.vand

/-- Paired jet product over the residue field for one exponent triple. -/
@[expose] def item (v j l a b d c x y z : Key) :=
  fuse (trays F left v j l c x y z) (trays F right a b d c x y z)

theorem panel (v j l a b d c x y z : Key) :
    let h := labels v j l c
    let i := labels a b d c
    let u := L x y z
    let w := R x y z
    Moments (item v j l a b d c x y z) (leader h i * shares u w)
      (30*h.sum*u.sum + 30*i.sum*w.sum)
      (h.second*u.second + i.second*w.second)
      (h.third*u.third + i.third*w.third) := by
  have e := (node_moments (labels v j l c) (L x y z)).product
    (node_moments (labels a b d c) (R x y z))
  have t (h i u w : Points F) :
      density F*h.vand*u.vand * (density F*i.vand*w.vand) =
      leader h i * shares u w := by unfold leader shares; ring
  rw [t] at e
  unfold item trays
  rw [read_labels,read_labels]
  exact e

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Jet
end
