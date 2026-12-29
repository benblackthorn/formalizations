module

public import Cyc22EraseSplitMinorRows

public section

/- The common complex probe amplitude need not be algebraic.
   It is proved nonzero, then cancelled before moment transfer. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
open scoped BigOperators Classical
open Dyad

variable {q : ℂ} {A V : Finset G} {b : Bool} {s t : F}

/-- Modulated selected component of the two-key null vector. -/
@[expose] def Probe.common (p : Probe q A V b s t) (k : F) :=
  chi q (k*s) * component p.x b s

theorem Probe.balance (p : Probe q A V b s t) (hq : IsPrimitiveRoot q 22)
    {k : F} (miss : k ∈ vacant A) :
    chi q (k*t) * component p.x b t = -p.common k ∧ p.common k ≠ 0 := by
  have e := empty_key hq p.mem b k miss
  rw [p.row hq] at e
  change p.common k + _ = 0 at e
  have v : chi q (k*t) * component p.x b t = -p.common k := by
    calc
      _ = p.common k + chi q (k*t) * component p.x b t - p.common k := by ring
      _ = _ := by rw [e,zero_sub]
  refine ⟨v,?_⟩
  intro bad
  rw [bad,neg_zero] at v
  rcases p.live with nz | nz
  · exact mul_ne_zero (chi_ne hq _) nz bad
  · exact mul_ne_zero (chi_ne hq _) nz v

private theorem undo (hq : IsPrimitiveRoot q 22) (k i : F) (w : ℂ) :
    w = chi q (-(k*i)) * (chi q (k*i) * w) := by
  rw [← mul_assoc,← chi_add hq,neg_add_cancel]
  simp [chi]

theorem Probe.signal (p : Probe q A V b s t) (hq : IsPrimitiveRoot q 22)
    {k : F} (miss : k ∈ vacant A) :
    component p.x b s = chi q (-(k*s)) * p.common k ∧
    component p.x b t = chi q (-(k*t)) * (-p.common k) := by
  refine ⟨undo hq k s _,?_⟩
  exact (undo hq k t _).trans (congrArg (fun w => chi q (-(k*t)) * w)
    (p.balance hq miss).1)

theorem Probe.hole_spike (p : Probe q A V b s t) (hq : IsPrimitiveRoot q 22)
    {k : F} (miss : k ∈ vacant A) (h y : F) :
    chi q (y*h) * component p.x b y =
      (spike q (k-h) s y - spike q (k-h) t y) * p.common k := by
  obtain ⟨u,v⟩ := p.signal hq miss
  by_cases ys : y = s
  · subst y
    rw [u,← mul_assoc,← chi_add hq,show s*h + -(k*s) = -((k-h)*s) by ring]
    simp [spike,p.ne]
  by_cases yt : y = t
  · subst y
    rw [v,← mul_assoc,← chi_add hq,show t*h + -(k*t) = -((k-h)*t) by ring]
    simp [spike,Ne.symm p.ne]
  rw [p.off _ ys yt]
  simp [spike,ys,yt]

theorem Probe.exclusive (p : Probe q A V b s t) (hq : IsPrimitiveRoot q 22)
    {k : F} (miss : k ∈ vacant A) (d : Bool) (h y j : F) (off : tag (!d) j ∈ A) :
    chi q (y*h) * (chi q (-(y*j)) * stripe q p.x b d j) =
    2 * (chi q ((s-y)*(j-h) + -((k-h)*s)) -
      chi q ((t-y)*(j-h) + -((k-h)*t))) * p.common k := by
  have step (i : F) :
      chi q ((i-y)*(j-h) + -((k-h)*i)) =
        chi q (y*h) * chi q (-(y*j)) * chi q (j*i) * chi q (-(k*i)) := by
    rw [show (i-y)*(j-h) + -((k-h)*i) = y*h + -(y*j) + j*i + -(k*i) by ring,
      chi_add hq,chi_add hq,chi_add hq]
  obtain ⟨u,v⟩ := p.signal hq miss
  rw [stripe_pair hq p.mem b d j off,p.row hq,u,v,step,step]
  ring

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Trace
end
