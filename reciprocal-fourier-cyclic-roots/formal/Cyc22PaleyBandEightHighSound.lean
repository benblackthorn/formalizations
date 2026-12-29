module

public import Cyc22PaleyBandEightHighPapers

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenSix

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField

open BandSeven.Parity

/-- Row omission code selected by the frame key. -/
@[expose] def omittedRow (a : Form) := code (key a)
/-- Three holes at zero and the signed gap radius. -/
@[expose] def holesAt (a : Form) := triple (fourRay (gap a))
/-- Opposite pair determined by the short representative. -/
@[expose] def pairAt (a : Form) := dyad (small a)

theorem sound (a : Form) : Admitted (omittedRow a) (holesAt a) (pairAt a) := by
  refine ⟨code_size (key a),?_,triple_card (four_ray_ne (gap a)),dyad_card (small_ne a),?_⟩
  · rcases a with ⟨⟨b,n⟩,_⟩|⟨n,_⟩
    · exact flat_clear b n
    · exact oblique_clear n
  · rcases a with ⟨⟨b,n⟩,i,j⟩|⟨n,i⟩
    · change Disjoint (triple (fourRay i)) (dyad (fourRay j.val))
      apply (distinct_iff (four_ray_ne j.val)).mpr
      exact fun h => (Finset.mem_erase.mp j.property).1 (dyad_inj h)
    · exact double_free (four_ray_ne i)

theorem actual (q : C22ProjectiveRoot) (a : Form) :
    Circuit q (omittedRow a) (holesAt a) (pairAt a) := by
  apply (criterion (q := q) (i := key a) (H := holesAt a) (d := small a)
    (sound a) (small_ne a)).mpr
  refine ⟨?_,fourRay (gap a),four_ray_ne _,rfl,?_⟩
  · rcases a with ⟨⟨b,n⟩,_⟩|⟨n,_⟩ <;> rfl
  · rcases a with ⟨⟨b,n⟩,_⟩|⟨n,i⟩
    · exact .inl (flat_mirror b n)
    · exact .inr rfl

/-- Physical masks reconstructed from the seven-six parameters. -/
@[expose] def physical (p : Parameters) : Masks :=
  labels p.1.1 p.2.1.1 p.2.1.2 (omittedRow p.2.2)
    (move p.1.2 (holesAt p.2.2)) (move p.1.2 (pairAt p.2.2))

theorem translated (a : Form) (z : F) :
    Admitted (omittedRow a) (move z (holesAt a)) (move z (pairAt a)) := by
  have h := sound a
  exact ⟨h.four,h.nz,by rw [move_card,h.three],by rw [move_card,h.two],move_apart h.apart⟩

theorem physical_mem (q : C22ProjectiveRoot) (p : Parameters) :
    physical p ∈ sector q :=
  (translated p.2.2 p.1.2).realize ((translate_iff q p.1.2).mpr (actual q p.2.2))
    p.1.1 p.2.1.1 p.2.1.2

end SevenSix

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
