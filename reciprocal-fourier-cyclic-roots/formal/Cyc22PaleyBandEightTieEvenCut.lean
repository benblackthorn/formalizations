module

public import Cyc22PaleyBandEightTieProgression

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.Parity
  renaming panel_of_card → panel_order

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

open BandSeven.Parity

variable {p n : Panel} {h : Three}

theorem even_coefficients (d : Tableau p.points h.sites n.points)
    (hs : h.total = 0) (hp : p.total = 0) (law : Law p h n.points) :
    h.product = 0 ∧ n.total = 0 ∧ qb n = 0 ∧ qb p = 0 := by
  obtain ⟨c,hc⟩ := panel_order d.column.1
  obtain ⟨a,v,w,r,f,g,t⟩ := halves (opposite_sums hs d.apart hc.symm)
  have h₂ := (law.center hp).1
  have h₁ : tide h n.points 1 ≠ 0 := fun e =>
    no_three_zeros hs d.apart hc.symm law.zero e h₂
  let k := tide h n.points 3 / tide h n.points 1
  have hk : tide h n.points 3 = k*tide h n.points 1 :=
    (div_mul_cancel₀ _ h₁).symm
  have ht := joint_top t hs d.apart hc.symm
  have hn := joint_newton t law.zero
  have hr := joint_residue t hs d.apart hc.symm law.zero h₁ h₂ hk
  have hw := joint_weighted t law.zero h₂ hk hr
  obtain ⟨hm,hq⟩ := rate_laws hp d.nz law h₁ hk hw
  obtain ⟨hb,hw₀,hs₀,hr₀,hk₀⟩ := progression ht hr hn hm (h.nonzero hs)
  exact ⟨hb,hs₀,by rw [t.nb,hw₀,hr₀]; ring,
    (mul_eq_zero.mp hq).resolve_right (sub_ne_zero.mpr hk₀)⟩

/-- Closure of a key set under additive inversion. -/
abbrev EvenKeys (K : Keys) : Prop := ∀ x ∈ K, -x ∈ K

theorem even_quartet (hs : p.total = 0) (he : qb p = 0) : EvenKeys p.points := by
  intro t ht
  rw [four_root,hs,he]
  have hh := quartic p ht
  rw [hs,he] at hh
  linear_combination hh

theorem even_holes (hs : h.total = 0) (hb : h.product = 0) :
    0 ∈ h.sites ∧ EvenKeys h.sites := by
  refine ⟨(h.roots 0).mp ?_,?_⟩
  · rw [cubic,hs,hb]; ring
  · intro t ht
    have hh := (h.roots t).mpr ht
    rw [cubic,hs,hb] at hh
    apply (h.roots _).mp
    rw [cubic,hs,hb]
    linear_combination -hh

theorem even_cut (d : Tableau p.points h.sites n.points)
    (hs : h.total = 0) (hp : p.total = 0) (law : Law p h n.points) :
    EvenKeys p.points ∧ 0 ∈ h.sites ∧ EvenKeys h.sites ∧ EvenKeys n.points := by
  obtain ⟨hb,hs₀,hn,hp₀⟩ := even_coefficients d hs hp law
  obtain ⟨hz,hh⟩ := even_holes hs hb
  exact ⟨even_quartet hp hp₀,hz,hh,even_quartet hs₀ hn⟩

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
