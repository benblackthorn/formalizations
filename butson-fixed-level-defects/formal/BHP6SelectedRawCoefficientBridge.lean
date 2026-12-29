module

public import BHP6DitaBoard

public section

namespace BHP6.Dita.RawChart

open Complex Matrix
open scoped ComplexConjugate

/-- Convert zero-based row numbers to the six positions of the Diţă matrix. -/
@[expose] def site : Fin 6 → Site := ![.o, .up, .s, .um, .vp, .vm]

/-- Lexicographic list of the fifteen increasing row pairs. -/
@[expose] def pair : Fin 15 → Fin 6 × Fin 6 :=
  ![(0,1),(0,2),(0,3),(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),
    (2,3),(2,4),(2,5),(3,4),(3,5),(4,5)]

/-- Signed monomial codes for the six ordered rows of the printed board:
(a,b) means I^a times the b-th unit-circle power. -/
@[expose] def token (i j : Fin 6) : ℤ × ℤ :=
  (![![(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)],
     ![(0,0),(2,0),(1,0),(3,0),(3,1),(1,1)],
     ![(0,0),(1,0),(2,0),(1,0),(3,0),(3,0)],
     ![(0,0),(3,0),(1,0),(2,0),(1,1),(3,1)],
     ![(0,0),(3,-1),(3,0),(1,-1),(2,0),(1,0)],
     ![(0,0),(1,-1),(3,0),(3,-1),(1,0),(2,0)]] : Fin 6 → Fin 6 → ℤ × ℤ) i j

/-- Integer real and imaginary parts of the selected power of `i`. -/
@[expose] def quarter (a : ℤ) : ℤ × ℤ :=
  match a % 4 with
  | 0 => (1,0)
  | 1 => (0,1)
  | 2 => (-1,0)
  | _ => (0,-1)

/-- The constant term and coefficients of the real and imaginary parts in an affine weight. -/
abbrev Triple := ℤ × ℤ × ℤ

/-- Coefficients of the real and imaginary row quotients in the basis `1,u,v`. -/
@[expose] def weight (p : Fin 15) (j : Fin 6) : Triple × Triple :=
  let e := pair p
  let a := token e.1 j
  let b := token e.2 j
  let (x,y) := quarter (a.1 - b.1)
  let d := a.2 - b.2
  if d = 0 then ((x,0,0),(y,0,0))
  else ((0,x,-d*y),(0,y,d*x))

/-- Evaluate the affine form in the two real phase coordinates. -/
@[expose] def scalar (x : Triple) (u v : ℝ) : ℝ :=
  (x.1 : ℝ) + (x.2.1 : ℝ)*u + (x.2.2 : ℝ)*v

/-- This is the original oriented row quotient, before the gauge W. -/
theorem weight_value (p : Fin 15) (j : Fin 6) (u v : ℝ)
    (huv : u*u+v*v = 1) :
    let e := pair p
    let c : ℂ := ⟨u,v⟩
    board c (site e.1) (site j) * conj (board c (site e.2) (site j)) =
      ⟨scalar (weight p j).1 u v, scalar (weight p j).2 u v⟩ := by
  dsimp only
  apply Complex.ext
  · fin_cases p <;> fin_cases j <;>
      norm_num [pair, site, board, six, weight, token, quarter, scalar,
        Complex.mul_re, Complex.mul_im] <;> nlinarith [huv]
  · fin_cases p <;> fin_cases j <;>
      norm_num [pair, site, board, six, weight, token, quarter, scalar,
        Complex.mul_re, Complex.mul_im] <;> nlinarith [huv]

/-- Negate the constant and both variable coefficients of an affine form. -/
@[expose] def negTriple (w : Triple) : Triple := (-w.1,-w.2.1,-w.2.2)

/-- Column entries use the two positive original site indices, independently
of any tangent basis. The two rows at each pair are real then imaginary. -/
@[expose] def rawTriple (p : Fin 15) (part : Fin 2) (h j : Fin 5) : Triple :=
  let e := pair p
  let w := weight p j.succ
  let t := if part = 0 then w.1 else w.2
  if h.succ = e.1 then t else if h.succ = e.2 then negTriple t else (0,0,0)

/-- Ascending quadratic coefficients after clearing the circle parametrization denominator. -/
@[expose] def chartCoefficients (r : Fin 30) (s : Fin 25) : List ℤ :=
  let (p,d) := (finProdFinEquiv : Fin 15 × Fin 2 ≃ Fin 30).symm r
  let (h,j) := (finProdFinEquiv : Fin 5 × Fin 5 ≃ Fin 25).symm s
  let x := rawTriple p d h j
  [x.1+x.2.1,2*x.2.2,x.1-x.2.1]

theorem scalar_clear (w : Triple) (t : ℝ) :
    (1+t^2)*scalar w ((1-t^2)/(1+t^2)) (2*t/(1+t^2)) =
      ((w.1+w.2.1 : ℤ) : ℝ) + (2*w.2.2 : ℤ)*t + (w.1-w.2.1 : ℤ)*t^2 := by
  have nz : (1+t^2 : ℝ) ≠ 0 := by nlinarith [sq_nonneg t]
  push_cast
  unfold scalar
  field_simp [nz]
  ring

/-- The chart vector is evaluated in the same ascending order as the
exact checker, at the literal pair/part and velocity coordinates. -/
theorem chart_at_labels (p : Fin 15) (d : Fin 2) (h j : Fin 5) (t : ℝ) :
    (chartCoefficients (finProdFinEquiv (p,d)) (finProdFinEquiv (h,j))).foldr
        (fun a acc => (a : ℝ) + t*acc) 0 =
      (1+t^2)*scalar (rawTriple p d h j)
        ((1-t^2)/(1+t^2)) (2*t/(1+t^2)) := by
  rw [scalar_clear]
  simp [chartCoefficients]; ring

/-- Before taking the two components, this is exactly the complex
coefficient of the dephased physical velocity at (h,j). -/
theorem original_coefficient (p : Fin 15) (h j : Fin 5) (u v : ℝ)
    (huv : u*u+v*v=1) :
    let e := pair p
    let c : ℂ := ⟨u,v⟩
    let w := board c (site e.1) (site j.succ) *
      conj (board c (site e.2) (site j.succ))
    (if h.succ = e.1 then w else if h.succ = e.2 then -w else 0) =
      ⟨scalar (rawTriple p 0 h j) u v, scalar (rawTriple p 1 h j) u v⟩ := by
  dsimp only
  rw [weight_value p j.succ u v huv]
  by_cases ha : h.succ = (pair p).1
  · simp [rawTriple, ha]
  · by_cases hb : h.succ = (pair p).2
    · have ne : (pair p).2 ≠ (pair p).1 := by simpa only [hb] using ha
      apply Complex.ext <;> simp [rawTriple, hb, ne, negTriple, scalar] <;> ring
    · apply Complex.ext <;> simp [rawTriple, ha, hb, scalar]

end BHP6.Dita.RawChart
