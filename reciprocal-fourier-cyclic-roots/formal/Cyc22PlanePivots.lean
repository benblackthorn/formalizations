module

public import Cyc22PlaneDegenerate

/-! Every complex affine dependence is detected by four exact integral determinants. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane

theorem normal_of_flat {a b c d : Point} (h : FlatFour a b c d) : NormalFour a b c d := by
  obtain ⟨abc, abd, acd, bcd⟩ := h
  have spin {x y z : Point} (p : bracket x y z = 0) : bracket y z x = 0 :=
    (bracket_cycle x y z).symm.trans p
  have flip {x y z : Point} (p : bracket x y z = 0) : bracket x z y = 0 := by
    rw [bracket_turn x y z, p, neg_zero]
  by_cases ab : exterior a b = origin
  case neg => exact ⟨_, ab, bracket_left a b, bracket_right a b, abc, abd⟩
  by_cases ac : exterior a c = origin
  case neg => exact ⟨_, ac, bracket_left a c, flip abc, bracket_right a c, acd⟩
  by_cases ad : exterior a d = origin
  case neg => exact ⟨_, ad, bracket_left a d, flip abd, flip acd, bracket_right a d⟩
  by_cases bc : exterior b c = origin
  case neg => exact ⟨_, bc, spin abc, bracket_left b c, bracket_right b c, bcd⟩
  by_cases bd : exterior b d = origin
  case neg => exact ⟨_, bd, spin abd, bracket_left b d, flip bcd, bracket_right b d⟩
  by_cases cd : exterior c d = origin
  case neg => exact ⟨_, cd, spin acd, spin bcd, bracket_left c d, bracket_right c d⟩
  exact no_pivot ab ac ad bc bd cd

theorem bracket_iff (a b c d : Point) : FlatFour a b c d ↔ KillsFour a b c d := by
  refine ⟨fun h => ?_, flat_of_kills⟩
  obtain ⟨n, hn, ha, hb, hc, hd⟩ := normal_of_flat h
  refine ⟨n.first, n.second, n.third, ?_, ?_⟩
  · intro e
    apply hn
    rw [origin_iff]
    simpa only [Int.cast_eq_zero] using e
  · simp only [scalar_form, ha, hb, hc, hd, Int.cast_zero, and_self]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Plane
