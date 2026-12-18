module

public import ConductorDescent.Statements.NineteenCirculants
public import ConductorDescent.Interval.NineteenTallies
import ConductorDescent.Support.Nineteen.CirculantFacts
import ConductorDescent.Support.Nineteen.ProfileIdentities
import ConductorDescent.Interval.NineteenMoment
import ConductorDescent.Interval.NineteenUniform

/-!
# The sign row vanishes, leaving one copy of each nonzero digit
-/

public section

namespace ConductorDescent.Statements

open Order19

namespace Order19

open Interval.Nineteen

theorem Fits.histograms {w v : Word} {D : Profiles} (h : Fits w v D)
    (hw : Content w) (hv : Content v) : Histograms w v :=
  ⟨h.bins.size,hw,hv,h.bins.zero,h.bins.other⟩

private theorem no_signs {Y : Time → ℤ} (hy : SignedCirculant Y)
    (bound : SquareBound Y) (t : Time) : Y t = 0 := by
  by_contra ne
  obtain ⟨a,b,four⟩ := hy.data.four bound.integral ⟨t,ne⟩
  exact four.impossible bound.integral

end Order19

/-- The square bound forces the signed circulant to vanish. Every admissible
profile contains one of each nonzero digit. -/
theorem uniform_profiles_at_nineteen :
  (∀ Y, SignedCirculant Y → SquareBound Y → ∀ t, Y t = 0) ∧
  ∀ w v D, Content w → Content v → Fits w v D → ∀ t, t ≠ 1 → D t = {1, 2, 3, 4} := by
  refine ⟨fun _ => no_signs, ?_⟩
  intro w v D hw hv h t ht
  have flat := (h.histograms hw hv).flat_counts
  refine Multiset.ext.mpr ?_
  intro d
  by_cases hd : d = 0
  · subst d
    rw [Multiset.count_eq_zero_of_notMem (h t ht).2.1]
    decide
  have tally : N w v t d + (if d = 0 then 2 else 0) = 2 * 4 := flat.2.2 t ht d
  rw [(h t ht).2.2.2 d hd,ite_eq_right hd] at tally
  rw [show (D t).count d = 1 by omega]
  exact (show ∀ x : Digit, x ≠ 0 → 1 = ({1,2,3,4} : Multiset Digit).count x by decide) _ hd

theorem uniform_profiles_at_nineteen_statement : UniformProfilesAtNineteen :=
  uniform_profiles_at_nineteen

end ConductorDescent.Statements
