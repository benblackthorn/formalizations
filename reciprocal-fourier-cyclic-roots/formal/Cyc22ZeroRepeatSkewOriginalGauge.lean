module

public import Cyc22ZeroRepeatSkewCyclicSpecialization
public import Cyc22TwelveSite

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.SkewPositive

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
  (parity residue phase phase_add phase_zero entry sign opp bit bit_zero bit_one sign_opp)
open scoped BigOperators

/-- The true row gauge cancels its original row factor, leaving one column
factor and the normalized exponent at the same q. -/
theorem original_entry_gauge (q : C22ProjectiveRoot) (U V : Finset (Fin 22))
    (i : ↥U) (j : ↥V) (oR oC scale m r c : K)
    (hR : residue i.val = oR+scale*r) (hC : residue j.val = oC+m*c) :
    phase q (-((scale*r)*oC)) * c22OrderedFourierMinor q U V i j =
      sign (parity i.val) (parity j.val) * phase q (oR*oC+oR*(m*c)) *
        phase q ((scale*m)*(r*c)) := by
  rw [entry,hR,hC,native_affine_phase]
  have cancel : phase q (-((scale*r)*oC)) * phase q ((scale*r)*oC) = 1 := by
    rw [← phase_add,neg_add_cancel,phase_zero]
  calc
    _ = (phase q (-((scale*r)*oC))*phase q ((scale*r)*oC)) *
        (sign (parity i.val) (parity j.val)*phase q (oR*oC+oR*(m*c))*
          phase q ((scale*m)*(r*c))) := by ring
    _ = _ := by rw [cancel,one_mul]

private theorem bit_pair (a b : Fin 2) :
    bit a*bit b = if b = a then 1 else -1 := by
  fin_cases a <;> fin_cases b <;> simp [bit_zero,bit_one]

/-- The normalized majority layer keeps the same common column factor
on both column parities. This is the actual row, not a free character. -/
theorem original_major_entry (q : C22ProjectiveRoot) (U V : Finset (Fin 22))
    (i : ↥U) (j : ↥V) (α : Fin 2) (oR oC scale m r c : K)
    (he : parity i.val = α) (hR : residue i.val = oR+scale*r) (hC : residue j.val = oC+m*c) :
    phase q (-((scale*r)*oC)) * c22OrderedFourierMinor q U V i j =
      sign α (parity j.val)*phase q (oR*oC+oR*(m*c))*phase q ((scale*m)*(r*c)) := by
  rw [original_entry_gauge q U V i j oR oC scale m r c hR hC,he]

/-- The minority row gauge includes the original majority column bit β:
the relative term has +1 on physical C (parity β) and −1 on N.
No phase is changed and no sign is inferred from the residue label. -/
theorem original_minor_entry (q : C22ProjectiveRoot) (U V : Finset (Fin 22))
    (i : ↥U) (j : ↥V) (α β : Fin 2) (oR oC scale m r c : K)
    (he : parity i.val = opp α) (hR : residue i.val = oR+scale*r) (hC : residue j.val = oC+m*c) :
    (bit β*phase q (-((scale*r)*oC)))*c22OrderedFourierMinor q U V i j =
      (if parity j.val = β then 1 else -1) *
        (sign α (parity j.val)*phase q (oR*oC+oR*(m*c))*phase q ((scale*m)*(r*c))) := by
  rw [mul_assoc,original_entry_gauge q U V i j oR oC scale m r c hR hC,he,sign_opp]
  calc
    _ = (bit β*bit (parity j.val)) *
        (sign α (parity j.val)*phase q (oR*oC+oR*(m*c))*phase q ((scale*m)*(r*c))) := by ring
    _ = _ := by rw [bit_pair]

end RF.CyclicRootRoles.At22.SkewPositive
