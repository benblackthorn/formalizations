module

public import Order25GapPairStripTriangle
public import Order25GapPairPure

public section

/- At one and the same exceptional tip, use slopes at h=1,2,3.
   Their second finite difference forces the third parameter to vanish. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open LegendrePairs.Order25.Lines (tone tone_zero)

theorem tip_vanish {z : Params} (hz : z ≠ (0,0,0)) {x : Modes} (all : Common (small z) x)
    (p a e : F) (hp : p ≠ 0) (he : e ≠ 0) : x (slot a 0) (p,p*e) = 0 := by
  by_contra live
  have tests (h : F) (hh : h ≠ 0) :
      z.1+3*a*z.2.2=0 ∧ z.2.1+inverseSlope a e h*z.2.2=0 := by
    let c := inverseSlope a e h
    have leg := meeting all p a c h e hp hh (incidence a e h hh)
    have nonzero : x (line a c (-h)) (p,p*c) ≠ 0 := by
      rw [leg]
      exact mul_ne_zero (phase_nz _) live
    exact two_tests all hp a c (-h) (slope_nz a e h he hh) (neg_ne_zero.mpr hh) nonzero
  obtain ⟨first,h₁⟩ := tests 1 one_ne_zero
  have h₂ := (tests 2 (by decide)).2
  have h₃ := (tests 3 (by decide)).2
  have vanish : (2*e^3)*z.2.2=0 := by
    rw [← curvature a e]
    calc
      _ = (z.2.1+inverseSlope a e 3*z.2.2) -
          2*(z.2.1+inverseSlope a e 2*z.2.2) +
          (z.2.1+inverseSlope a e 1*z.2.2) := by ring
      _ = 0 := by rw [h₃,h₂,h₁,mul_zero,sub_zero,add_zero]
  have third := (mul_eq_zero.mp vanish).resolve_left
    (mul_ne_zero (by decide : (2:F) ≠ 0) (pow_ne_zero 3 he))
  rw [third,mul_zero,add_zero] at first h₁
  exact hz (Prod.ext first (Prod.ext h₁ third))

theorem line_vanish {z : Params} (hz : z ≠ (0,0,0)) {x : Modes} (all : Common (small z) x)
    (p a c h : F) (hp : p ≠ 0) (hc : c ≠ 0) (hh : h ≠ 0) :
    x (line a c (-h)) (p,p*c) = 0 := by
  let e := (a^3-(a-h*c)^3)/h
  have equal : a^3-(a-h*c)^3=h*e :=
    ((mul_comm h e).trans (div_mul_cancel₀ _ hh)).symm
  have he : e ≠ 0 := by
    intro bad
    rw [bad,mul_zero] at equal
    have same := congrArg (fun u : F => u^3) (sub_eq_zero.mp equal)
    have back : ∀ u : F, (u^3)^3=u := by decide
    change (a^3)^3=((a-h*c)^3)^3 at same
    rw [back,back] at same
    have kill : h*c=0 := by
      calc
        _ = a-(a-h*c) := by ring
        _ = 0 := sub_eq_zero.mpr same
    exact mul_ne_zero hh hc kill
  rw [meeting all p a c h e hp hh equal,tip_vanish hz all p a e hp he,mul_zero]

theorem mixed_vanish {z : Params} (hz : z ≠ (0,0,0)) {x : Modes} (all : Common (small z) x) :
    mixedRead x = 0 := by
  funext s k p r
  let c := r.val/p.val
  have hc : c ≠ 0 := div_ne_zero r.property p.property
  have value : p.val*c=r.val := (mul_comm _ _).trans (div_mul_cancel₀ _ p.property)
  change x (s,k) (p.val,r.val)=0
  rw [← value]
  by_cases same : k=4
  · subst k
    have key : (s,(4:F)) = slot (s-1) 0 := by simp [slot]
    rw [key]
    exact tip_vanish hz all p.val (s-1) c p.property hc
  · let h := (4:F)-k
    let a := s-1+h*c
    have hh : h ≠ 0 := sub_ne_zero.mpr (Ne.symm same)
    have key : (s,k) = line a c (-h) := by
      apply Prod.ext
      · change s = a+(-h)*c+1
        unfold a
        ring
      · change k = -h+4
        unfold h
        ring
    rw [key]
    exact line_vanish hz all p.val a c h p.property hc hh

theorem rational_kill {z : Params} (hz : z ≠ (0,0,0)) (c : Axis)
    (X : Motion ℚ) (h : X ∈ velocities ℚ phase (shifted z) c) :
    mixedRead (inspect X) = 0 := by
  have e := (at_marks z c 0 X).2.mp h
  exact mixed_vanish hz e.1

end LegendrePairs.Order25.FifthCensus.GapPair.Projected.Strips
end
