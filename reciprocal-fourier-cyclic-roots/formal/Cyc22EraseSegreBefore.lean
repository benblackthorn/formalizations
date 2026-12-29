module

public import Cyc22EraseSegreNonroot

public section

/- Both overlaps use an arbitrary scalar localization lift. No
   finiteness of the special algebra or of its support is assumed. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.SegreFamily
open scoped BigOperators Classical

attribute [local irreducible] roster

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q : ℂ} {k : ↥(roster q)}
variable {m : SegreFamily q R} {p : Fibre m.s →ₐ[ℂ] ℂ}

theorem before_original
    (hq : IsPrimitiveRoot q 22) (reg : RegularAt m.g)
    (known : SegreRead m.zeroSlots k p) :
    Nonempty (SegreWindow m.zeroSlots k p) := by
  obtain ⟨h,w,line,α,nα,image⟩ := known
  have ca := ((member q k.val.1 k.val.2).mp k.property).1
  obtain ⟨I,hI⟩ := Finset.card_pos.mp (show 0 < k.val.1.card by rw [ca]; decide)
  have card : Fintype.card G = 22 := ZMod.card 22
  obtain ⟨L,hL⟩ := Finset.card_pos.mp (show 0 < (k.val.1ᶜ).card by
    rw [Finset.card_compl,card,ca]; decide)
  let c := m.gauge k h w L I ((line.2.2.2 L).mpr hL) ((line.1 I).mpr hI)
  have live : p (m.zeroSlots c.L c.I) ≠ 0 := by
    rw [image]
    exact mul_ne_zero (mul_ne_zero nα c.nzX) c.nzD
  rcases canonicalOpen (m.F c.L c.I) with @⟨T,ringT,algT,ρ,loc⟩
  let : CommRing T := ringT
  let : Algebra ℂ T := algT
  obtain ⟨loc₀,φ,rows⟩ := chart_maps (m := m) (c := c) loc reg rfl rfl
  obtain ⟨t,mark⟩ := Plane.open_lift loc₀ p _ (inv_mul_cancel₀ live)
  exact ⟨⟨Fibre (ρ m.s),h,w,line,c,specialArrow ρ m.s,
    φ,t,loc₀,mark,read_mark hq rows mark line nα image,rows⟩⟩

theorem before_entry (hq : IsPrimitiveRoot q 22)
    (reg : RegularAt m.g) (k₀ : ↥(roster q)) (L I : G)
    (live : p (m.zeroSlots L I) ≠ 0) (off : p (m.zeroSlots 0 0) = 0) :
    ∃ j : ↥(roster q), SegreRead m.zeroSlots j p := by
  let one : G → ℂ := fun _ => 1
  let spike : G → ℂ := fun i => if i = 0 then 1 else 0
  have nx : wave q spike L ≠ 0 := by
    rw [← wave_read]
    simp [fwd,spike,phase,Cyc22.LengthInterface.coeff,mul_ite]
  let c := m.gauge k₀ one spike L I nx one_ne_zero
  rcases canonicalOpen (m.F c.L c.I) with @⟨T,ringT,algT,ρ,loc⟩
  let : CommRing T := ringT
  let : Algebra ℂ T := algT
  obtain ⟨loc₀,φ,rows⟩ := chart_maps (m := m) (c := c) loc reg rfl rfl
  obtain ⟨t,mark⟩ := Plane.open_lift loc₀ p _ (inv_mul_cancel₀ live)
  exact read_new hq rows mark live off

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.SegreFamily

namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
open scoped BigOperators Classical

attribute [local irreducible] roster

variable {q : ℂ}

theorem isolate (hq : IsPrimitiveRoot q 22) (rad : Transversality q)
    (k₀ : ↥(roster q)) (d : Plane) (p : d.Special q →ₐ[ℂ] ℂ)
    (off : p (d.common q) = 0) :
    ∃ k : ↥(roster q), SegreRead (d.F q) k p ∧
      ∀ x, p x = 0 → ∃ a, p a ≠ 0 ∧ a*x = 0 := by
  have reg := (d.family q).saturated_regular
  have hz : p (d.F q 0 0) = 0 := by
    have e : d.F q 0 0 = d.common q := (d.moving q).equal_diagonal 0
    rw [e,off]
  obtain ⟨L,I,live⟩ := SegreFamily.some_entry (m := d.moving q) (d.section_one q) p
  obtain ⟨k,seen⟩ := SegreFamily.before_entry (m := d.moving q) (p := p)
    hq reg k₀ L I live hz
  obtain ⟨win⟩ := SegreFamily.before_original (m := d.moving q) (k := k) (p := p)
    hq reg seen
  exact ⟨k,window_fields (k := k) (p := p) hq (d.generated hq) (d.section_one q)
    (rad k.val k.property) win⟩

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Plane.Interior
end
