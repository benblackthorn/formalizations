module

public import Cyc22PaleySevenTones
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
  renaming colour_digit → sign_label

theorem sign_class : ∀ e : Bool, ∀ x ∈ colour e, ∀ y : F,
    signedDigit x = signedDigit y → y ∈ colour e := by decide

variable {q : C22ProjectiveRoot} {a b x y z w : F} {Z : Keys} {A B C T : ℂ}

theorem ToneFit.two_per_sign (h : ToneFit q a b Z A B C T)
    (hn : B ≠ 0 ∨ C ≠ 0) (e : Bool) : (Z ∩ colour e).card ≤ 2 := by
  by_contra hb
  have h₃ : 2 < (Z ∩ colour e).card := Nat.lt_of_not_ge hb
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card.mp h₃
  obtain ⟨h₁,h₂⟩ := Finset.mem_inter.mp hx
  obtain ⟨h₃,h₄⟩ := Finset.mem_inter.mp hy
  obtain ⟨h₅,h₆⟩ := Finset.mem_inter.mp hz
  have hs := h.equal_sum hn h₁ h₃ h₁ h₅ hxy hxz
    ((sign_label e x h₂).trans (sign_label e y h₄).symm)
    ((sign_label e x h₂).trans (sign_label e z h₆).symm)
  exact hyz (add_left_cancel hs)

theorem ToneFit.no_two_pairs (h : ToneFit q a b Z A B C T)
    (hn : B ≠ 0 ∨ C ≠ 0) (ho : 0 ∈ Z)
    (hx : x ∈ Z ∩ colour false) (hy : y ∈ Z ∩ colour false)
    (hz : z ∈ Z ∩ colour true) (hw : w ∈ Z ∩ colour true)
    (hxy : x ≠ y) (hzw : z ≠ w) : False := by
  obtain ⟨xu,xp⟩ := Finset.mem_inter.mp hx
  obtain ⟨yu,yp⟩ := Finset.mem_inter.mp hy
  obtain ⟨zu,zp⟩ := Finset.mem_inter.mp hz
  obtain ⟨wu,wp⟩ := Finset.mem_inter.mp hw
  have p : signedDigit x = 1 := sign_label false x xp
  have r : signedDigit y = 1 := sign_label false y yp
  have s : signedDigit z = -1 := sign_label true z zp
  have t : signedDigit w = -1 := sign_label true w wp
  have eq := h.equal_sum hn xu yu zu wu hxy hzw (p.trans r.symm) (s.trans t.symm)
  have hh := h.compare hn xu yu xu ho zu ho hxy (p.trans r.symm)
    (by rw [p,s,show signedDigit 0 = 0 by decide]; norm_num)
  have he : x*y = -(z*w) := by
    linear_combination -hh - z*eq
  have hne := congrArg signedDigit he
  rw [← neg_one_mul (z*w),digit_mul,digit_mul,digit_mul,p,r,s,t,
    show signedDigit (-1) = -1 by decide] at hne
  norm_num at hne

end SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
