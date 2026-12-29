module

public import Cyc22PaleySixFieldCommon
public import Cyc22PaleySevenFourProbe
public import Cyc22PaleySevenFourFactor

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField.FourRow

open SixField

variable {q : C22ProjectiveRoot} {A B : Signal} {k l d z : F} {C D : Keys}

theorem amps_plus (g : ChannelsAt q (strip k l) (gaps k l) C D A B) (hl : l ≠ 0)
    (h : F) {v : F} (hv : v ∈ C) :
    (amps q A B k l h).value (capWave q ((v-h)*l)) = 0 := by
  have he : probe q A h k v + probe q B h k v = 0 := by
    rw [probe,probe,← add_mul,← Pi.add_apply,← ft_add,g.plus v hv,zero_mul]
  rw [probe_strip hl g.left,probe_gaps hl g.right] at he
  simp only [Septet.value,amps]
  linear_combination he

theorem amps_sign (g : ChannelsAt q (strip k l) (gaps k l) C D A B) (hl : l ≠ 0)
    {h : F} (hh : h ∈ D) : (amps q A B k l h).sign = 0 := by
  have he : probe q A h k h - probe q B h k h = 0 := by
    rw [probe,probe,← sub_mul,← Pi.sub_apply,← ft_sub,g.minus h hh,zero_mul]
  rw [probe_strip hl g.left,probe_gaps hl g.right] at he
  simp only [sub_self,zero_mul,add_zero,capWave_zero,one_pow,mul_one] at he
  simp only [Septet.sign,amps,zero_mul,add_zero]
  linear_combination he

/-- Vanishing of the signed polynomial expression in the six symmetric coefficients. -/
abbrev Hits (q : C22ProjectiveRoot) (r : Six) : Prop :=
  let p := capWave q
  Derived.signed (r.e1 p) (r.e2 p) (r.e3 p) (r.e4 p) (r.e5 p) (r.e6 p) = 0

/-- Requirement that vanishing at every normalized shift forces the six standard keys. -/
abbrev Force (q : C22ProjectiveRoot) : Prop :=
  ∀ (r : Six) (t : F), r.sites.card = 6 → t ≠ 0 →
    (∀ s ∈ normD, Hits q (r.shift t s)) → r.sites = sixKeys

theorem strip_hit (g : ChannelsAt q (strip k l) (gaps k l) C (shorter z d) A B)
    (hl : l ≠ 0) (hd : d ≠ 0) (r : Six) (hc : r.sites.card = 6)
    (he : C = arcs z d r.sites) {s : F} (hs : s ∈ normD) : Hits q (r.shift (l*d) s) := by
  have hh : z+s*d ∈ shorter z d := by rw [← small_read]; exact arc_mem z d hs
  refine Septet.forced (amps q A B k l (z+s*d)) q (r.shift (l*d) s) (by
    rw [Six.shift_size _ (mul_ne_zero hl hd),hc]) (amps_live g _) ?_ (amps_sign g hl hh)
  intro u hu
  rw [Six.shift,Six.map_sites] at hu
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
  have hy : z+x*d ∈ C := by rw [he]; exact arc_mem z d hx
  rw [show l*d*(x-s) = (z+x*d-(z+s*d))*l by ring]
  exact amps_plus g hl _ hy

/-- Both shifted equations apply to the same actual C and D, including
when one or both signed sites are also present in the six-set. -/
theorem wide_of_force (need : Force q) : WideLaw q := by
  rintro k l z d C hl hd hc ⟨A,B,g⟩
  obtain ⟨hx,hy⟩ := rebase k l
  rw [hx,hy] at g
  obtain ⟨r,hr,he⟩ := Six.actual_frame z hd hc
  have hm := mul_ne_zero (show (2:F) ≠ 0 by decide) hl
  have hb := need r (2*l*d) hr (mul_ne_zero hm hd)
    (fun _ hs => strip_hit g hm hd r hr he hs)
  rw [he,hb,wide]

end SevenField.FourRow

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
