module

import Cyc22EraseLinesFactor
public import Cyc22EraseSegreScale

public section

/- Every genuine marked gauge point meeting the reference
   produces a point on the literal saturated common section. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane
open scoped BigOperators Classical
open Transfer

attribute [local irreducible] roster

variable {q : ℂ}
variable {k : ↥(roster q)} {h w : G → ℂ} {c : Choice q k h w} {d : Plane}

/-- Segre family of coordinate products on the selected chart. -/
@[expose] def products (c : Choice q k h w) : SegreFamily q (After c) where
  s := base c
  g := radial c
  F i j := coord c (.time i) * coord c (.first j)
  H i j := coord c (.time i) * coord c (.second j)
  μ := c.μ
  ν := c.ν
  balanced := c.balanced
  time i := own_row (c := c) (AlgHom.id ℂ (After c)) i
  freq j := by
    calc
      _ = fwd q (fun i => coord c (.time i)) j * coord c (.second j) := by
        rw [fwd,fwd,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_assoc]
      _ = _ := other_row (c := c) (AlgHom.id ℂ (After c)) j
  annihilate i l := by
    have e : coord c (.first l) + dual q (fun j => coord c (.second j)) l = 0 :=
      opposite_row (c := c) (AlgHom.id ℂ (After c)) l
    calc
      _ = coord c (.time i) *
          (coord c (.first l) + dual q (fun j => coord c (.second j)) l) := by
        rw [mul_add,dual,dual,Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_left_comm]
      _ = 0 := by rw [e,mul_zero]
  minor L I i j := by ring
  mixed L I i j := by ring

/-- Outer product of the wave of the second vector and the first vector. -/
@[expose] def sheet (q : ℂ) (h w : G → ℂ) (i j : G) := wave q w i * h j

theorem image_of_site (mu : d.μ = c.μ) (nu : d.ν = c.ν)
    (line : Lines q k.val.1 k.val.2 h w)
    {z : special c →ₐ[ℂ] ℂ} (site : Site c z)
    (lit : reference (sheet q h w) d.coeff ≠ 0) :
    ∃ p : d.Special q →ₐ[ℂ] ℂ, SegreRead (d.F q) k p := by
  let χ := z.comp (specialize (base c))
  have at_zero : χ (products c).s = 0 := by
    change z (specialize (base c) (base c)) = 0
    rw [parameter_zero,map_zero]
  have image (i j : G) : χ ((products c).F i j) = sheet q h w i j := by
    change χ (coord c (.time i) * coord c (.first j)) = _
    rw [map_mul]
    exact congrArg₂ (· * ·) (site.markX i) (site.markD j)
  let D := χ (reference (products c).F d.coeff)
  have nz : D ≠ 0 := by
    have value : D = reference (sheet q h w) d.coeff := by
      unfold D
      rw [reference,reference,map_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [map_mul,χ.commutes,image]
    rw [value]
    exact lit
  have reg : RegularAt (products c).g := Cyc22.LengthInterface.Erasure.Moving.Patch.regular c
  obtain ⟨p,read⟩ := normalize_map (m := products c) (d := d) mu nu reg χ at_zero
    D⁻¹ (inv_mul_cancel₀ nz)
  refine ⟨p,h,w,line,D⁻¹,inv_ne_zero nz,?_⟩
  intro i j
  rw [read,image,sheet,mul_assoc]

/-- Nonvanishing of the sum of the two support charges at every roster mark. -/
@[expose] def charged (d : Plane) (q : ℂ) : Prop :=
  ∀ k : ↥(roster q), (∑ i ∈ A q k, d.μ i) + (∑ j ∈ B q k, d.ν j) ≠ 0

/-- Existence at each mark of a line pair with nonzero reference evaluation. -/
@[expose] def visible (d : Plane) (q : ℂ) : Prop :=
  ∀ k : ↥(roster q), ∃ h w : G → ℂ, Lines q k.val.1 k.val.2 h w ∧
    reference (sheet q h w) d.coeff ≠ 0

theorem all_images (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (dir : d.charged q) (lit : d.visible q) (k : ↥(roster q)) :
    ∃ p : d.Special q →ₐ[ℂ] ℂ, SegreRead (d.F q) k p := by
  obtain ⟨h,w,line,nz⟩ := lit k
  have ca := ((member q k.val.1 k.val.2).mp k.property).1
  obtain ⟨I,hI⟩ := Finset.card_pos.mp (show 0 < k.val.1.card by rw [ca]; decide)
  have card : Fintype.card G = 22 := ZMod.card 22
  obtain ⟨L,hL⟩ := Finset.card_pos.mp (show 0 < (k.val.1ᶜ).card by
    rw [Finset.card_compl,card,ca]; decide)
  let c := (d.family q).gauge k h w L I ((line.2.2.2 L).mpr hL) ((line.1 I).mpr hI)
  have good : charge c ≠ 0 := dir k
  obtain ⟨a,data⟩ := local_data (k := k) hq line (rad k.val k.property)
  obtain ⟨z,site⟩ := marked_site c (marks_of_lines (k := k) hq line) hq data good
  exact image_of_site (d := d) rfl rfl line site nz

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane
end
