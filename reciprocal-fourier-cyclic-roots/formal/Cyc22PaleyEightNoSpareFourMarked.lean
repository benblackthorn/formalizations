module

import Cyc22PaleyEightNoSpareDisjoint
public import Cyc22PaleyEightNoSpareFourNormalize

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace FourCut

open FiveCut

/-- Low and fourth-order constraints on the *actual* minus keys,
not on a candidate unordered radius. -/
abbrev Marked (Y : Keys) (m : CentralFold.TripleJets.Labels) (t : Quartet) (d : F) :=
  ∀ n, n ≤ 4 → (∑ x ∈ Y, (polyAt t m d x).coeff n) = 0

theorem Marked.low {Y : Keys} {m : CentralFold.TripleJets.Labels} {t : Quartet} {d : F}
    (h : Marked Y m t d) : agrees Y t m d := fun n k => h n (by omega)

variable {q : C22ProjectiveRoot} {X Y C D : Keys} {m : CentralFold.TripleJets.Labels} {t : Quartet}

theorem Normal.center (f : Normal X Y C D) (hm : Clean m)
    (e : Sites m = missing X Y) : center3 m = 0 := by
  have h := f.m0
  rw [← e,tot,CentralFold.QuadJets.Seven.Low.total,three_sum hm,← add_assoc] at h
  exact h

theorem Normal.mean_zero (f : Normal X Y C D)
    (e : positions t = Cᶜ) : mean (slots t) = 0 := by
  have i : Indexed (slots t) Cᶜ := by rw [← e]; exact slots_cover t
  rw [Seven.Exterior.mean,i.mass_eq f.toFrame.freq,show Seven.Low.total (Cᶜ) = 0 from f.w0,zero_div]

theorem Normal.marked (f : Normal X Y C D) (h : Holds q X Y C D)
    (e : Sites m = missing X Y) (ht : Separated t) (u : positions t = Cᶜ)
    {d : F} (hd : d ∈ D) : Marked Y m t d := by
  obtain ⟨A,B,w⟩ := h
  have s := (full_seven w f.dis f.toFrame.cover f.c).1
  have v := border_zero w f.dis f.c u e (Finset.mem_inter.mpr ⟨s hd,hd⟩)
  have a : argument t d = d := by
    rw [argument,opposite_slots,Seven.Exterior.mean_neg,f.mean_zero u,neg_zero,add_zero]
  intro n hn
  have z := vanish_poly v ht (by omega : n ≤ 6)
  rwa [a] at z

theorem Normal.low_moments (f : Normal X Y C D) (h : Holds q X Y C D)
    (hm : Clean m) (e : Sites m = missing X Y) :
    powerAt Y m 0 = 0 ∧ powerAt Y m 1 = 0 ∧
    (powerAt Y m 2 ≠ 0 → powerAt Y m 3 = 0) := by
  obtain ⟨t,ht,u⟩ := quartet f.toFrame.freq
  obtain ⟨d,k,ne,v⟩ := Finset.card_eq_two.mp f.d
  have a := (f.marked h e ht u (show d ∈ D by rw [v]; simp)).low
  have b := (f.marked h e ht u (show k ∈ D by rw [v]; simp)).low
  obtain ⟨p,r⟩ := start_coeff a
  have s := (start_coeff b).2
  have l : powerAt Y m 1 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    rw [sub_mul,r,s,sub_zero,mul_zero]
  refine ⟨p,l,fun z => ?_⟩
  rw [paired_moment ne z (second_read a p l) (second_read b p l)
    (third_read a l) (third_read b l),f.center hm e,zero_mul]

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
