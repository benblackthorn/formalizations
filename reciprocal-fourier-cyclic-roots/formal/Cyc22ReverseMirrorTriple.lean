module

public import Cyc22ReverseMirrorTriad
public import Cyc22IntegralRoots
public import Cyc22RestCubicTrace

/-! The same three uncovered frequencies satisfy both signed head conditions. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

/-- Opposite unit residues in the normalized smaller column layer. -/
abbrev tips := @Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SixField.normD
/-- Zero and both signs of four in the normalized complement. -/
abbrev visible : Keys := {0,4,-4}

theorem head_vanishes {q : C22ProjectiveRoot} {k s u r t : F} {E D : Keys}
    {w : Signal} (h : Weight q k E rowFour D w) (hk : k ≠ 0) (he : E.card = 3)
    (hv : ∀ x ∈ E, x^3 = s*x^2-u*x+r) (ht : t ∈ D) : headTerm s u t = 0 := by
  by_contra hl
  refine forbids h he (triad k t) ?_ (full_three he hk hv hl)
  intro j
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl
  · exact h.axis_zero
  · exact h.cross_zero
  exact h.edit_zero ht

private theorem heads {s u : F} (hp : headTerm s u 1 = 0)
    (hn : headTerm s u (-1) = 0) : s = 0 ∧ u = 6 := by
  unfold headTerm at hp hn
  have h : 8*s = 0 := by linear_combination hn - hp
  have hs := (mul_eq_zero.mp h).resolve_left (show (8 : F) ≠ 0 by decide)
  refine ⟨hs,?_⟩
  rw [hs] at hp
  linear_combination -hp

private theorem third_vanishes {E : Keys} {r : F} (he : E.card = 3)
    (hv : ∀ x ∈ E, x^3 = 0*x^2-6*x+r) : r = 0 := by
  have j := (TwoDouble.Top.cubic_trace (k := 0) (B := 6) (C := r) he (by
    intro x hx
    linear_combination hv x hx)).2
  unfold TwoDouble.Top.driven at j
  rw [show -(6 : F)^5 = 1 by decide,show 6*(6 : F)^2 = 7 by decide] at j
  have hu : 7*r^2 = 0 := by linear_combination j
  have hr := (mul_eq_zero.mp hu).resolve_left (show (7 : F) ≠ 0 by decide)
  by_contra hn
  exact pow_ne_zero 2 hn hr

theorem forced_triple {q : C22ProjectiveRoot} {k : F} {E : Keys}
    {w : Signal} (h : Weight q k E rowFour tips w) (hk : k ≠ 0)
    (he : E.card = 3) : E = visible := by
  obtain ⟨u,r,hr⟩ := IntegralJet.cubic he
  have hv := fun x hx => (hr x).mp hx
  obtain ⟨hs,hu⟩ := heads (head_vanishes h hk he hv (show (1:F) ∈ tips by simp [tips,SixField.normD,
      SixField.normD]))
    (head_vanishes h hk he hv (show (-1:F) ∈ tips by simp [tips,SixField.normD]))
  rw [hs,hu] at hr
  have hz := third_vanishes he (fun x hx => (hr x).mp hx)
  rw [hz] at hr
  ext x
  have z : x^3 - (0*x^2-6*x+0) = x*(x-4)*(x+4) := by
    have hx : (22 : F) = 0 := by decide
    linear_combination x * hx
  rw [hr,← sub_eq_zero,z,mul_eq_zero,mul_eq_zero,sub_eq_zero,add_eq_zero_iff_eq_neg]
  simp [visible,or_assoc]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Reverse.Mirror
