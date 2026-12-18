module

public import ConductorDescent.Applications.PhaseLabels
public import ConductorDescent.Applications.SplitPairs
import ConductorDescent.Applications.LagSites
import ConductorDescent.Applications.MovingCycles

/-!
# Changing all nonidentity labels by a sign

If no three nonidentity labels are related by division, a ratio
detects whether precisely one of its endpoints is the identity.
Changing the signs of all nonidentity slots then preserves every
pentagon partition.
-/

public section

namespace ConductorDescent

/-- No ratio of two nonidentity labels is a nonidentity label. -/
@[expose]
def RatioFree (S : Finset ℂ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ 1 → y ≠ 1 → z ≠ 1 → x / y ≠ z

/-- The unit sign determined by the fifth-power label. -/
@[expose]
noncomputable def labelSign (z : ℂ) : ℂ := if z = 1 then 1 else -1

theorem sign_unit (z : ℂ) : ‖labelSign z‖ = 1 := by
  unfold labelSign
  split <;> simp

private theorem sign_star (z : ℂ) : star (labelSign z) = labelSign z := by
  unfold labelSign
  split <;> simp

private theorem sign_crossing {S : Finset ℂ} (hs : RatioFree S) {x y z : ℂ}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (gz : z ≠ 1)
    (ny : y ≠ 0) (he : x / y = z) : labelSign x * labelSign y = -1 := by
  have hne : x ≠ y := fun h => gz (by rw [← he, h, div_self ny])
  unfold labelSign
  split
  · next ht =>
      rw [ite_eq_right (fun h => hne (ht.trans h.symm)), one_mul]
  next ht =>
    rw [ite_eq_left (show y = 1 from by
      by_contra hn
      exact hs _ hx _ hy _ hz ht hn gz he), mul_one]

private theorem sign_split {S : Finset ℂ} (hs : RatioFree S) {x y z w : ℂ}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hw : w ∈ S)
    (nz : z ≠ 0) (nw : w ≠ 0) (he : x / y = z / w)
    (hg : labelSign x * labelSign y ≠ 1) : labelSign z * labelSign w = -1 := by
  by_cases h : y = 1
  · rw [h, div_one] at he
    exact sign_crossing hs hz hw hx (by intro h'; simp [h, h', labelSign] at hg) nw he.symm
  have hx' : x = 1 := by
    by_contra hn
    simp [labelSign, h, hn] at hg
  rw [hx'] at he
  rw [mul_comm]
  exact sign_crossing hs hw hz hy h nz (by rw [← inv_div, ← he, one_div, inv_inv])

theorem RatioFree.sign_products {S : Finset ℂ} (hs : RatioFree S) {x y z w : ℂ}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hw : w ∈ S)
    (nx : x ≠ 0) (ny : y ≠ 0) (nz : z ≠ 0) (nw : w ≠ 0)
    (he : x / y = z / w) : labelSign x * labelSign y = labelSign z * labelSign w := by
  by_cases ht : labelSign x * labelSign y = 1
  · by_cases hu : labelSign z * labelSign w = 1
    · exact ht.trans hu.symm
    have := sign_split hs hz hw hx hy nx ny he.symm hu
    rw [ht] at this
    norm_num at this
  have hu := sign_split hs hx hy hz hw nz nw he ht
  exact (sign_split hs hz hw hx hy nx ny he.symm (by rw [hu]; norm_num)).trans hu.symm

/-- Change the sign of every letter outside the fifth roots. -/
@[expose]
noncomputable def flipOutside {G : Type*} (W : G → ℂ) : G → ℂ :=
  fun i => labelSign (W i ^ 5) * W i

variable {G : Type*} {A B : G → ℂ}

private theorem completed_flip (W : G → ℂ) :
    completedRow (flipOutside W) = flipOutside (completedRow W) := by
  funext i
  cases i with
  | none => simp [flipOutside, completedRow, labelSign]
  | some i => rfl

private theorem site_flip (A B : G → ℂ) :
    sites (flipOutside A) (flipOutside B) = flipOutside (sites A B) := by
  rw [sites, completed_flip, completed_flip]
  funext i
  cases i <;> rfl

private theorem row_flip {r : ℕ} {W : G → ℂ}
    (hw : SplitsIntoCycles r 5 (completedRow W)) :
    SplitsIntoCycles r 5 (completedRow (flipOutside W)) := by
  rw [completed_flip]
  exact move_cycles hw (fun i => labelSign (completedRow W i ^ 5))
    (fun _ => sign_unit _) (fun _ _ he => congrArg labelSign he)

/-- A simultaneous sign change preserves all the prescribed partitions
if there is no nontrivial ratio relation. -/
theorem SplitPair.flip [Fintype G] [Group G] {r : ℕ}
    (hp : SplitPair r A B) (hs : RatioFree (labels A ∪ labels B)) :
    SplitPair r (flipOutside A) (flipOutside B) := by
  refine ⟨fun i => by rw [flipOutside, norm_mul, sign_unit, hp.1, one_mul],
    fun i => by rw [flipOutside, norm_mul, sign_unit, hp.2.1, one_mul],
    row_flip hp.2.2.1, row_flip hp.2.2.2.1, fun t ht => ?_⟩
  have hm (i : Option G ⊕ Option G) : sites A B i ^ 5 ∈ labels A ∪ labels B := by
    cases i with
    | inl x => exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)
    | inr y => exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, rfl⟩)
  have hn := sites_unit hp.1 hp.2.1
  have nz (i : Option G ⊕ Option G) : sites A B i ^ 5 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero))
  have hc := hp.2.2.2.2 t ht
  rw [corrected_product] at hc
  let f (i) := labelSign (sites A B i ^ 5) * labelSign (sites A B (advance t i) ^ 5)
  have hw := move_cycles hc f (fun i => by unfold f; rw [norm_mul, sign_unit, sign_unit, one_mul])
    (fun i j he => by
      rw [product_label 5 _ _ (hn _), product_label 5 _ _ (hn _)] at he
      exact hs.sign_products (hm _) (hm _) (hm _) (hm _) (nz _) (nz _) (nz _) (nz _) he)
  rw [corrected_product, site_flip]
  apply Eq.mp _ hw
  congr 1
  funext i
  unfold f
  rw [flipOutside, flipOutside, star_mul, sign_star, mul_mul_mul_comm]
  ring

end ConductorDescent
