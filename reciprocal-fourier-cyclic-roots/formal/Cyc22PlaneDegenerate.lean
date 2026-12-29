module

public import Cyc22PlaneCramer

/-! A nonzero integer normal even if every two-direction pivot has vanished. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

/-- An integer normal and its four vanishing evaluations. -/
abbrev NormalFour (a b c d : Point) : Prop :=
  ∃ n : Point, n ≠ origin ∧ scalar n a = 0 ∧ scalar n b = 0 ∧
    scalar n c = 0 ∧ scalar n d = 0

theorem parallel_normal {w : Point} (hw : w ≠ origin) :
    ∃ n : Point, n ≠ origin ∧ ∀ x : Point, exterior w x = origin → scalar n x = 0 := by
  by_cases hz : w.first = 0 ∧ w.second = 0
  · refine ⟨⟨0, -w.third, w.second⟩, ?_, ?_⟩
    · intro h
      have ht : -w.third = 0 := congrArg Point.second h
      exact hw ((origin_iff w).mpr ⟨hz.1, hz.2, neg_eq_zero.mp ht⟩)
    · intro x hx
      refine Eq.trans ?_ (show (exterior w x).first = 0 from congrArg Point.first hx)
      simp only [scalar, exterior]
      ring
  · refine ⟨⟨-w.second, w.first, 0⟩, ?_, ?_⟩
    · intro h
      have hs : -w.second = 0 := congrArg Point.first h
      exact hz ⟨congrArg Point.second h, neg_eq_zero.mp hs⟩
    · intro x hx
      refine Eq.trans ?_ (show (exterior w x).third = 0 from congrArg Point.third hx)
      simp only [scalar, exterior]
      ring

theorem common_axis {a b c d w : Point} (hw : w ≠ origin)
    (ha : exterior w a = origin) (hb : exterior w b = origin)
    (hc : exterior w c = origin) (hd : exterior w d = origin) : NormalFour a b c d := by
  obtain ⟨n, hn, h⟩ := parallel_normal hw
  exact ⟨n, hn, h a ha, h b hb, h c hc, h d hd⟩

theorem no_pivot {a b c d : Point}
    (ab : exterior a b = origin) (ac : exterior a c = origin) (ad : exterior a d = origin)
    (bc : exterior b c = origin) (bd : exterior b d = origin) (cd : exterior c d = origin) :
    NormalFour a b c d := by
  by_cases ha : a = origin
  · by_cases hb : b = origin
    · by_cases hc : c = origin
      · by_cases hd : d = origin
        · rw [ha, hb, hc, hd]
          exact ⟨⟨1, 0, 0⟩, by decide, by decide, by decide, by decide, by decide⟩
        · exact common_axis hd (exterior_reversed ad) (exterior_reversed bd)
            (exterior_reversed cd) (exterior_self d)
      · exact common_axis hc (exterior_reversed ac) (exterior_reversed bc)
          (exterior_self c) cd
    · exact common_axis hb (exterior_reversed ab) (exterior_self b) bc bd
  · exact common_axis ha (exterior_self a) ab ac ad

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
