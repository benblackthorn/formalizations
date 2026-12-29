module

import Cyc22SevenGauss
public import Cyc22TwelveEightOpposite

/-! The ordered even and odd bands are the negative and positive classes of one mark. -/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
  renaming fifth_sign → fifth_values

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Exact labels of the two bands relative to the missing frequency. -/
abbrev Tone (V : Shore) (h : F) (ε : Bool) : Prop :=
  ∀ z : F, z ≠ 0 → (shade V h z = 1 ↔ z ^ 5 = -Plane.mark ε) ∧
    (shade V h z = -1 ↔ z ^ 5 = Plane.mark ε)

theorem Frame.tone {q : C22ProjectiveRoot} {U V : Shore} {X : Keys} {t h : F}
    (fr : Frame U V X t h) (same : Same q V X t h) : ∃ ε, Tone V h ε := by
  obtain ⟨a, b, ha, hb, pa, pb⟩ := fr.both same
  obtain ⟨ε, e⟩ := mark_for (fifth_values _ hb)
  have unif : Uniform V h := fr.uniform same
  have na : a ^ 5 ≠ b ^ 5 := by
    intro eq
    have r := unif hb eq
    rw [pa, pb] at r
    exact (by decide : (1 : ℚ) ≠ -1) r
  have ea : a ^ 5 = -Plane.mark ε := by
    rw [← e]
    exact (binary_sign (fifth_values _ ha) (fifth_values _ hb)).resolve_left na
  refine ⟨ε, ?_⟩
  intro z hz
  have dis := (Plane.sign_ne (Plane.mark_sign ε)).2
  rcases binary_sign (fifth_values _ hz) (Plane.mark_sign ε) with p | n
  · have odd : shade V h z = -1 := (unif hb (p.trans e.symm)).trans pb
    rw [odd, p]
    exact ⟨iff_of_false (by decide) (Ne.symm dis), iff_of_true rfl rfl⟩
  · have even : shade V h z = 1 := (unif ha (n.trans ea.symm)).trans pa
    rw [even, n]
    exact ⟨iff_of_true rfl rfl, iff_of_false (by decide) dis⟩

theorem Tone.agree {V : Shore} {h : F} {ε : Bool} (r : Tone V h ε)
    {x y : F} (nx : x ≠ 0) (ny : y ≠ 0) (same : shade V h x = shade V h y) :
    x ^ 5 = y ^ 5 := by
  rcases shade_sign V h nx with p | n
  · exact ((r x nx).1.mp p).trans ((r y ny).1.mp (same.symm.trans p)).symm
  · exact ((r x nx).2.mp n).trans ((r y ny).2.mp (same.symm.trans n)).symm

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve.Eight
