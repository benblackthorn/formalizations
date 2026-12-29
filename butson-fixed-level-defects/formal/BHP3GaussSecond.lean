module

public import BHP3GaussFirst


public section

/- Second XY representative (3,1), namely (1,1) in the original dual.
Use the same Gauss.evaluate, including both exceptional unordered pairs. -/
namespace BHP3Rect.Gauss

/-- Exponents in the special four-dimensional Fourier block. -/
@[expose] def secondPower : Bits → Bits → F
  | (false,false), (false,false) => 3
  | (false,false), (false,true)  => 2
  | (false,false), (true,false)  => 0
  | (false,false), (true,true)   => 3
  | (false,true),  (false,false) => 2
  | (false,true),  (false,true)  => 1
  | (false,true),  (true,false)  => 4
  | (false,true),  (true,true)   => 2
  | (true,false),  (false,false) => 0
  | (true,false),  (false,true)  => 4
  | (true,false),  (true,false)  => 2
  | (true,false),  (true,true)   => 0
  | (true,true),   (false,false) => 3
  | (true,true),   (false,true)  => 2
  | (true,true),   (true,false)  => 0
  | (true,true),   (true,true)   => 3

theorem second_exponent (A B : Bits) : exponent (3,1) A B = secondPower A B := by
  rcases A with ⟨a,b⟩
  rcases B with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

variable {K : Type*} [CommRing K]

/-- Signed character matrix at the special representative frequency. -/
@[expose] def specialNormal (χ : Phase K) (v : F) : Matrix Bits Bits K :=
  Matrix.of fun A B =>
    (if opposite A B then (-1 : K) else 1) * χ.val (v * secondPower A B)

theorem second_entry [IsDomain K] (χ : Phase K) (hn : χ.val 1 ≠ 1)
    (d : K) (hd : 10*d = 1) {u v : F} (hu : u*v = 1) (A B : Bits) :
    (2*d) * gaussian χ u (3,1) A B = specialNormal χ v A B := by
  rw [evaluate χ hn hu, second_exponent]
  unfold specialNormal
  rw [Matrix.of_apply]
  cases opposite A B
  · change (2*d) * (5 * χ.val (v * secondPower A B)) = 1 * χ.val (v * secondPower A B)
    linear_combination (χ.val (v * secondPower A B)) * hd
  · change (2*d) * ((-5) * χ.val (v * secondPower A B)) = (-1) * χ.val (v * secondPower A B)
    linear_combination -(χ.val (v * secondPower A B)) * hd

end BHP3Rect.Gauss
