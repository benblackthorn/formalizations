module

public import Cyc22PaleyMixedPolynomial

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

theorem wave_corner (q : C22ProjectiveRoot) (P N : Keys) (t s : F) :
    signPair P N (fun i j => capWave q (i*t+j*s)) =
      signedWave q P N t * signedWave q P N s := by
  simp only [capWave_add]
  exact signPair_sep P N (fun i => capWave q (i*t)) (fun j => capWave q (j*s))

theorem mixed_line_eval (q : C22ProjectiveRoot) (P N : Keys) (t u v r s w : F) :
    signPair P N (mixedStencil (capWave q) t u v r s w) =
      signedWave q P N t * (signedWave q P N s - signedWave q P N w) +
      signedWave q P N u * (signedWave q P N w - signedWave q P N r) +
      signedWave q P N v * (signedWave q P N r - signedWave q P N s) := by
  unfold mixedStencil
  simp only [pair_plus,pair_minus,wave_corner,mul_sub]

/-- A fixed linear combination of a signed wave and its translate is constant. -/
abbrev ShiftLine (q : C22ProjectiveRoot) (P N T : Keys) (d : F) (a b c : ℂ) : Prop :=
  ∀ t ∈ T, a * signedWave q P N t + b * signedWave q P N (t+d) = c

/-- Signed double sums vanish for every monomial on the translated triples. -/
abbrev ShiftOrders (P N T : Keys) (d : F) : Prop :=
  ∀ t ∈ T, ∀ u ∈ T, ∀ v ∈ T, ∀ k : ℕ,
    signPair P N (mixedStencil (fun x => x^k) t u v (t+d) (u+d) (v+d)) = 0

/-- Eliminate a,b,c over the complex numbers. Only one of a,b is
needed nonzero at this stage; the other is needed in the line test. -/
theorem shift_orders {q : C22ProjectiveRoot} {P N T : Keys} {d : F} {a b c : ℂ}
    (h : ShiftLine q P N T d a b c) (hb : b ≠ 0) : ShiftOrders P N T d := by
  intro t ht u hu v hv k
  apply mixed_moment q
  rw [mixed_line_eval]
  have he (x : F) (hx : x ∈ T) :
      b * signedWave q P N (x+d) = c - a * signedWave q P N x :=
    eq_sub_iff_add_eq.mpr ((add_comm _ _).trans (h x hx))
  apply mul_left_cancel₀ hb
  rw [mul_zero]
  let g := signedWave q P N
  calc
    _ = g t * (b*g (u+d)-b*g (v+d)) + g u * (b*g (v+d)-b*g (t+d)) +
        g v * (b*g (t+d)-b*g (u+d)) := by dsimp only [g]; ring
    _ = 0 := by dsimp only [g]; rw [he u hu,he v hv,he t ht]; ring

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
