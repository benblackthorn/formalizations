module

public import RFT31OriginalSixDifferences

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot.FaceBridge

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth
open NinthRoster Mod60

/-- Permutation of time induced by the move on a fixed strand. -/
@[expose] def sitePerm18 (m : Move60) (b : Bool) : Time ≃ Time where
  toFun := siteAt m b
  invFun k := (↑(m.frame.time⁻¹) : Time) *
    (if m.frame.rev b then m.frame.shift b - k else k - m.frame.shift b)
  left_inv := by
    intro j
    have q : (↑(m.frame.time⁻¹) : Time) * (m.frame.time : Time) = 1 :=
      congrArg (fun u : Timeˣ => (u : Time)) (inv_mul_cancel m.frame.time)
    cases e : m.frame.rev b <;> simp [siteAt,e,← mul_assoc,q]
  right_inv := by
    intro k
    have q : (m.frame.time : Time) * (↑(m.frame.time⁻¹) : Time) = 1 :=
      congrArg (fun u : Timeˣ => (u : Time)) (mul_inv_cancel m.frame.time)
    cases e : m.frame.rev b <;> simp [siteAt,e,← mul_assoc,q]

theorem site_triple (m : Move60) (b : Bool) (i j k : Time) :
    siteAt m b (i+j-k) = siteAt m b i + siteAt m b j - siteAt m b k := by
  cases e : m.frame.rev b <;> simp [siteAt,e] <;> ring

private theorem half_unique18 (x : Time) (n : x ≠ 0) (h : x+x = 0) : x = 13 := by
  have e := congrArg (fun k : Time => k.val) h
  change (x+x).val = 0 at e
  rw [ZMod.val_add] at e
  have f := ZMod.val_lt x
  have p : x.val ≠ 0 := by
    intro z
    apply n
    apply index.injective
    apply Fin.ext
    exact z
  apply index.injective
  apply Fin.ext
  change x.val = 13
  omega

/-- The unit sends the unique nonzero element of order two to itself. -/
theorem site_half (m : Move60) (b : Bool) (i : Time) :
    siteAt m b (i+13) = siteAt m b i + 13 := by
  have e := site_triple m b (i+13) (i+13) i
  have k : i+13+(i+13)-i = i := by
    rw [show i+13+(i+13)-i=i+((13:Time)+13) by ring,
      show (13:Time)+13=0 by decide,add_zero]
  rw [k] at e
  have h : (siteAt m b (i+13) - siteAt m b i) +
      (siteAt m b (i+13) - siteAt m b i) = 0 := by
    calc
      _ = (siteAt m b (i+13)+siteAt m b (i+13)-siteAt m b i) -
          siteAt m b i := by ring
      _ = _ := by rw [← e,sub_self]
  have n : siteAt m b (i+13) - siteAt m b i ≠ 0 := by
    apply sub_ne_zero.mpr
    intro bad
    have j : i+13=i := (sitePerm18 m b).injective bad
    have a : (13:Time) = 0 := add_left_cancel (j.trans (add_zero i).symm)
    exact (by decide : (13:Time) ≠ 0) a
  have s := half_unique18 _ n h
  calc
    _ = siteAt m b i + (siteAt m b (i+13) - siteAt m b i) := by ring
    _ = _ := by rw [s]

theorem site_odd (m : Move60) (b : Bool) :
    13 * (siteAt m b 1 - siteAt m b 0) = (13:Time) := by
  have e := site_half m b 0
  rw [zero_add] at e
  calc
    _ = siteAt m b 13 - siteAt m b 0 := by
      cases a : m.frame.rev b <;> simp [siteAt,a] <;> ring
    _ = _ := by rw [e]; ring

/-- The parameter part disappears on an equal-height pair. -/
theorem same_level18 {a d : Fin 6} {m : Move60}
    (ok : accept (SixInputs.X a) (SixInputs.X d) m = true)
    (b : Bool) (i j : Time) (h : gapH (SixInputs.X d) b i j = 0) :
    (6 : ℤ) ∣ gapC (SixInputs.X d) b i j - signedGap gapC (SixInputs.X a) m b i j := by
  obtain ⟨q,p⟩ := read_move (extra_narrow a) (extra_narrow d) ok b i j
  rw [h] at q
  have z : signedGap gapH (SixInputs.X a) m b i j = 0 := by
    cases e : m.reflect <;> simp [e,signAt,P1827Certificate.signed] at q ⊢ <;> omega
  rw [z,mul_zero,sub_zero] at p
  obtain ⟨k,hk⟩ := p
  exact ⟨k,by omega⟩

end RFT31.OriginalSix.Pilot.FaceBridge
