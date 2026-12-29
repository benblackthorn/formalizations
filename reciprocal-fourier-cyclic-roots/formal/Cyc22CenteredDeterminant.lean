module

public import Cyc22CapWave

/-!
# A four-column alternating polynomial with the original positive phase
-/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.Centered

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Four row offsets and three anchored column offsets. The centering
identities are what permit reflection with no residual scalar. -/
structure Frame where
  /-- First coordinate of the centered row quadruple. -/
  i : F
  /-- Second coordinate of the centered row quadruple. -/
  j : F
  /-- Third coordinate of the centered row quadruple. -/
  k : F
  /-- Fourth coordinate of the centered row quadruple. -/
  m : F
  /-- First coordinate of the centered frame column triple. -/
  a : F
  /-- Second coordinate of the centered frame column triple. -/
  b : F
  /-- Third coordinate of the centered frame column triple. -/
  c : F
  row : i+j+k+m = 0
  col : a+b+c = 0

/-- The positive Fourier entry evaluated at the product of the two scales. -/
@[expose] noncomputable def turn (q : C22ProjectiveRoot) (u r t : F) : ℂ :=
  capWave q (u*(r*t))

/-- The three even permutations minus the three odd permutations. -/
@[expose] noncomputable def triple (f g h : F → ℂ) (a b c : F) : ℂ :=
  f a*g b*h c + f b*g c*h a + f c*g a*h b -
    (f a*g c*h b + f c*g b*h a + f b*g a*h c)

/-- Expand the determinant in column four, with signs −,+,−,+. -/
@[expose] noncomputable def alt (f g h j : F → ℂ) (a b c d : F) : ℂ :=
  -triple g h j a b c * f d + triple f h j a b c * g d -
    triple f g j a b c * h d + triple f g h a b c * j d

/-- Alternating expression in the waves of the four centered row sites. -/
@[expose] noncomputable def chord (q : C22ProjectiveRoot) (u : F)
    (p : Frame) (d : F) : ℂ :=
  alt (turn q u p.i) (turn q u p.j) (turn q u p.k) (turn q u p.m) p.a p.b p.c d

theorem anchored (q : C22ProjectiveRoot) (u : F) (p : Frame) (d : F)
    (hd : d = p.a ∨ d = p.b ∨ d = p.c) : chord q u p d = 0 := by
  rcases hd with rfl | rfl | rfl <;> unfold chord alt triple <;> ring

/-- Keep the four cofactors in their literal order. -/
@[expose] noncomputable def coI (q : C22ProjectiveRoot) (u : F) (p : Frame) : ℂ :=
  -triple (turn q u p.j) (turn q u p.k) (turn q u p.m) p.a p.b p.c

/-- Cofactor omitting the second row coordinate. -/
@[expose] noncomputable def coJ (q : C22ProjectiveRoot) (u : F) (p : Frame) : ℂ :=
  triple (turn q u p.i) (turn q u p.k) (turn q u p.m) p.a p.b p.c

/-- Negated triple expression omitting the third row coordinate. -/
@[expose] noncomputable def coK (q : C22ProjectiveRoot) (u : F) (p : Frame) : ℂ :=
  -triple (turn q u p.i) (turn q u p.j) (turn q u p.m) p.a p.b p.c

/-- Triple expression omitting the last row coordinate. -/
@[expose] noncomputable def coM (q : C22ProjectiveRoot) (u : F) (p : Frame) : ℂ :=
  triple (turn q u p.i) (turn q u p.j) (turn q u p.k) p.a p.b p.c

theorem expansion (q : C22ProjectiveRoot) (u : F) (p : Frame) (d : F) :
    chord q u p d =
      coI q u p * turn q u p.i d + coJ q u p * turn q u p.j d +
      coK q u p * turn q u p.k d + coM q u p * turn q u p.m d := by
  simp only [chord, alt, coI, coJ, coK, coM, neg_mul, sub_eq_add_neg]

private theorem rescale (f g h j : F → ℂ) (w x y z : ℂ) (a b c d : F) :
    alt (fun t => w*f t) (fun t => x*g t) (fun t => y*h t) (fun t => z*j t) a b c d =
      w*x*y*z * alt f g h j a b c d := by
  unfold alt triple
  ring

/-- Reflecting all four frequencies changes u to −u. The product of the
four translation factors is exactly one. -/
theorem mirror (q : C22ProjectiveRoot) (u : F) (p : Frame) (d r : F) :
    alt (turn q u p.i) (turn q u p.j) (turn q u p.k) (turn q u p.m)
      (r-p.a) (r-p.b) (r-p.c) (r-d) = chord q (-u) p d := by
  have ht (x : F) : (fun v => turn q u x (r-v)) =
      (fun v => turn q u x r * turn q (-u) x v) := by
    funext v
    unfold turn
    rw [← capWave_add]
    congr 1
    ring
  have prod : turn q u p.i r * turn q u p.j r * turn q u p.k r * turn q u p.m r = 1 := by
    unfold turn
    rw [← capWave_add, ← capWave_add, ← capWave_add,
      show u*(p.i*r)+u*(p.j*r)+u*(p.k*r)+u*(p.m*r) = u*((p.i+p.j+p.k+p.m)*r) by ring,
      p.row, zero_mul, mul_zero, capWave_zero]
  change alt (fun v => turn q u p.i (r-v)) (fun v => turn q u p.j (r-v))
      (fun v => turn q u p.k (r-v)) (fun v => turn q u p.m (r-v)) p.a p.b p.c d = _
  rw [ht p.i, ht p.j, ht p.k, ht p.m, rescale, prod, one_mul, chord]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.Centered
end
