module

public import Cyc22RectResidual

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

variable {M N : Finset Key} {q : ℂ}

/-- Survey coefficients selected for the indicated layer and degree. -/
noncomputable def weights (j : Read M N) : Coeff :=
  Classical.choose (survey_at (if j.val.1 then N else M) j.val.2 j.property.1)

theorem proper (j : Read M N) :
    Survey (if j.val.1 then N else M) j.val.2 (weights j) :=
  Classical.choose_spec (survey_at (if j.val.1 then N else M) j.val.2 j.property.1)

/-- Weighted character evaluation divided by the corresponding power of the slope. -/
@[expose] noncomputable def probe (q : ℂ) (w : Coeff) (i : ℕ) (x : Key) : ℂ :=
  ev q (weigh w (fun z => pulse (z*x))) / (slope q)^i

/-- Signed normalized character probe in the upper matrix. -/
@[expose] noncomputable def upper (q : ℂ) (M N : Finset Key) (i : Tag) (j : Read M N) : ℂ :=
  tint i.1 j.val.1 (probe q (weights j) j.val.2 i.2)

theorem neg_spec {x : ℂ} {r : Key} (h : specializes q x r) : specializes q (-x) (-r) := by
  obtain ⟨c,e,a⟩ := (specializes_iff q x r).mp h
  refine specializes_of_eval_aug (scale (-1) c) ?_ ?_
  · rw [ev,mass_scale]
    change ((-1:ℤ):ℂ) * ev q c = -x
    simp [e]
  · rw [aug,mass_scale]
    change ((-1:ℤ):Key) * aug c = -r
    simp [a]

theorem specialize_probe (hq : IsPrimitiveRoot q 22) (i : Tag) (j : Read M N) :
    (reduction hq).spec (upper q M N i j) (lower M N i j) := by
  have start := (proper j).start i.2
  have e := after_dividing hq _ j.val.2 j.property.2 start.low
  rw [start.lead] at e
  apply (reduction_spec_iff hq _ _).mpr
  change specializes q (tint i.1 j.val.1 (probe q (weights j) j.val.2 i.2))
    (tint i.1 j.val.1 (i.2^j.val.2/fact j.val.2))
  have h : specializes q (probe q (weights j) j.val.2 i.2) (i.2^j.val.2/fact j.val.2) := e
  unfold tint
  by_cases row : i.1=true
  · rw [ite_eq_left row,ite_eq_left row]
    by_cases col : j.val.1=true
    · rw [ite_eq_left col,ite_eq_left col]
      exact neg_spec h
    · rw [ite_eq_right col,ite_eq_right col]
      exact h
  · rw [ite_eq_right row,ite_eq_right row]
    exact h

theorem independent (hq : IsPrimitiveRoot q 22) {X Y : Finset Key}
    (ord : Y.card≤X.card) (long : X.card≤M.card) (short : Y.card≤N.card)
    (cut : X.card≤10) : Change.free (rows X Y) (upper q M N) :=
  Change.nonsingular (reduction hq) _ _ _ (fun i _ j => specialize_probe hq i j)
    (residual ord long short cut)

end Cyc22.Rect
