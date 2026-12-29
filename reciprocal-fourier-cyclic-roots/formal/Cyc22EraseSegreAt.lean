module

import Cyc22EraseLinesFactor
public import Cyc22EraseSegreMaps

public section

/- A surviving denominator need not correspond to the address
   eventually read on the overlap. The assisting point is the
   principal lift of p, not a preassigned marked point. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.SegreFamily
open scoped BigOperators Classical
open Transfer Transfer.Residue

variable {S T : Type} [CommRing S] [Algebra ℂ S] [CommRing T] [Algebra ℂ T]
variable {q : ℂ} {k : ↥(roster q)} {h w : G → ℂ} {c : Choice q k h w}
variable {F : G → G → S} {p : S →ₐ[ℂ] ℂ}
variable {ρ : S →ₐ[ℂ] T} {φ : special c →ₐ[ℂ] T} {t : T →ₐ[ℂ] ℂ}

theorem point_image (rows : OverlapRows c F ρ φ) (mark : ∀ a, t (ρ a) = p a) (i j : G) :
    p (F i j) = (p (F c.L c.I) * (gauges c)⁻¹) *
      primalAt (t.comp φ) i * leftAt (t.comp φ) j := by
  let z := t.comp φ
  let d := F c.L c.I
  have e : p (F i j) = p d * z (gaugeProduct c i j) := by
    rw [← mark (F i j),rows i j,map_mul,mark]; rfl
  rw [e,gaugeProduct,map_mul,map_mul,z.commutes]
  change p d * ((gauges c)⁻¹ * primalAt z i * leftAt z j) =
    p d * (gauges c)⁻¹ * primalAt z i * leftAt z j
  ring

theorem zero_radial (rows : OverlapRows c F ρ φ) (mark : ∀ a, t (ρ a) = p a)
    (live : p (F c.L c.I) ≠ 0) (off : p (F 0 0) = 0) :
    (t.comp φ) (specialize (base c) (radial c)) = 0 := by
  have nz : p (F c.L c.I) * (gauges c)⁻¹ ≠ 0 :=
    mul_ne_zero live (inv_ne_zero (mul_ne_zero c.nzX c.nzD))
  have e := (point_image rows mark 0 0).symm.trans off
  rw [mul_assoc] at e
  rw [← gauge_diagonal c 0,map_mul]
  exact (mul_eq_zero.mp e).resolve_left nz

theorem read_new (hq : IsPrimitiveRoot q 22)
    (rows : OverlapRows c F ρ φ) (mark : ∀ a, t (ρ a) = p a)
    (live : p (F c.L c.I) ≠ 0) (off : p (F 0 0) = 0) :
    ∃ j : ↥(roster q), SegreRead F j p := by
  let z := t.comp φ
  have hr := zero_radial rows mark live off
  refine ⟨Observed.address hq z hr,leftAt z,Observed.rightAt z,Observed.pair hq z hr,
    p (F c.L c.I) * (gauges c)⁻¹,mul_ne_zero live (inv_ne_zero
      (mul_ne_zero c.nzX c.nzD)),?_⟩
  intro i j
  rw [Observed.primal_read hq z]
  exact point_image rows mark i j

theorem read_mark (hq : IsPrimitiveRoot q 22)
    (rows : OverlapRows c F ρ φ) (mark : ∀ a, t (ρ a) = p a)
    (line : Lines q k.val.1 k.val.2 h w)
    {α : ℂ} (nz : α ≠ 0) (image : ∀ i j, p (F i j) = α * wave q w i * h j) :
    Site c (t.comp φ) := by
  let z := t.comp φ
  have live : p (F c.L c.I) ≠ 0 := by
    rw [image]
    exact mul_ne_zero (mul_ne_zero nz c.nzX) c.nzD
  have scale : p (F c.L c.I) * (gauges c)⁻¹ = α := by
    rw [image,mul_assoc α (wave q w c.L) (h c.I)]
    change α * gauges c * (gauges c)⁻¹ = α
    have ng : gauges c ≠ 0 := mul_ne_zero c.nzX c.nzD
    rw [mul_assoc,mul_inv_cancel₀ ng,mul_one]
  have same (i j : G) : primalAt z i * leftAt z j = wave q w i * h j := by
    have e := point_image rows mark i j
    rw [scale,image,mul_assoc α,mul_assoc α] at e
    exact (mul_left_cancel₀ nz e).symm
  have primal : primalAt z = wave q w := by
    funext i
    apply mul_right_cancel₀ c.nzD
    have e := same i c.I
    rwa [Observed.d_gauge z] at e
  have left : leftAt z = h := by
    funext j
    apply mul_left_cancel₀ c.nzX
    have e := same c.L j
    rwa [primal] at e
  have known : SegreRead F k p := ⟨h,w,line,α,nz,image⟩
  obtain ⟨time,freq,_,_⟩ := marks_of_lines (k := k) hq line
  refine ⟨zero_radial rows mark live (known.diagonal 0),congrFun primal,congrFun left,
    ?_,time,freq⟩
  intro j
  change dualAt z j = u0 q h j
  rw [Observed.dual_read hq z,left]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.SegreFamily
end
