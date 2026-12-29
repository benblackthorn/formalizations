module

public import BHP3GaussScalar
public import BHP3GaussFrame


public section

/- A single phase is used for every term of both letters. The coefficient
v in the phase is the inverse of u, not u itself. -/
namespace BHP3Rect.Gauss

variable {K : Type*} [CommRing K]

/-- Weighted sum of squared dual coordinates in the diagonalizing frame. -/
@[expose] def exponent (ν : Plane) (A B : Bits) : F :=
  (pairing ν (basis A B).p)^2 + other A B * (pairing ν (basis A B).q)^2

private theorem factors (χ : Phase K) (u : F) (ν : Plane) (A B : Bits) :
    gaussian χ u ν A B = affine χ u (pairing ν (basis A B).p) *
      affine χ (u * weight A B) (pairing ν (basis A B).q) := by
  unfold gaussian affine
  rw [← Equiv.sum_comp (frameEquiv A B)
      (fun y => χ.val (u * quad A B y - pairing ν y)), Fintype.sum_prod_type,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [frameEquiv_apply]
  change χ.val (u * quad A B (through (basis A B) (s,t)) -
      pairing ν (through (basis A B) (s,t))) =
    χ.val (u*s^2 - pairing ν (basis A B).p*s) *
    χ.val (u*weight A B*t^2 - pairing ν (basis A B).q*t)
  rw [diagonal, ← χ.add]
  apply congrArg χ.val
  simp only [pairing, through]
  ring1

private theorem homogeneous [IsDomain K] (χ : Phase K) (hn : χ.val 1 ≠ 1)
    {u v : F} (hu : u*v = 1) (A B : Bits) :
    G χ u * G χ (u * weight A B) = if opposite A B then -5 else 5 := by
  unfold weight
  cases opposite A B
  · change G χ u * G χ (u*1) = 5
    rw [mul_one]
    exact square_product χ hn hu
  · exact twist_product χ hn hu

theorem evaluate [IsDomain K] (χ : Phase K) (hn : χ.val 1 ≠ 1)
    {u v : F} (hu : u*v = 1) (ν : Plane) (A B : Bits) :
    gaussian χ u ν A B =
      (if opposite A B then (-5 : K) else 5) * χ.val (v * exponent ν A B) := by
  have hw : (u * weight A B) * (v * other A B) = 1 := by
    calc
      _ = (u*v) * (weight A B * other A B) := by ring1
      _ = 1 := by rw [hu, weight_inv, one_mul]
  rw [factors, affine_eq χ hu, affine_eq χ hw, ← homogeneous χ hn hu A B]
  unfold exponent
  rw [mul_add v, ← mul_assoc v (other A B), χ.add]
  ring1

-- XY (1,0), i.e. αβ (3,4). The sign, separate from this exponent,
-- is negative exactly for the two opposite-bit pairs 03,12 and reverses.
/-- Exponents in the generic four-dimensional Fourier block. -/
@[expose] def firstPower : Bits → Bits → F
  | (false,_), (false,_) => 0
  | (false,_), (true,false) => 3
  | (false,_), (true,true) => 1
  | (true,false), (false,_) => 3
  | (true,true), (false,_) => 1
  | (true,false), (true,false) => 1
  | (true,false), (true,true) => 4
  | (true,true), (true,false) => 4
  | (true,true), (true,true) => 2

theorem first_exponent (A B : Bits) : exponent (1,0) A B = firstPower A B := by
  rcases A with ⟨a,b⟩
  rcases B with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Signed character matrix of the generic frequency after evaluating the quadratic sums. -/
@[expose] def normal (χ : Phase K) (v : F) : Matrix Bits Bits K :=
  Matrix.of fun A B =>
    (if opposite A B then (-1 : K) else 1) * χ.val (v * firstPower A B)

theorem first_entry [IsDomain K] (χ : Phase K) (hn : χ.val 1 ≠ 1)
    (d : K) (hd : 10*d = 1) {u v : F} (hu : u*v = 1) (A B : Bits) :
    (2*d) * gaussian χ u (1,0) A B = normal χ v A B := by
  rw [evaluate χ hn hu, first_exponent]
  unfold normal
  rw [Matrix.of_apply]
  cases opposite A B
  · change (2*d) * (5 * χ.val (v * firstPower A B)) = 1 * χ.val (v * firstPower A B)
    linear_combination (χ.val (v * firstPower A B)) * hd
  · change (2*d) * ((-5) * χ.val (v * firstPower A B)) = (-1) * χ.val (v * firstPower A B)
    linear_combination -(χ.val (v * firstPower A B)) * hd

end BHP3Rect.Gauss
