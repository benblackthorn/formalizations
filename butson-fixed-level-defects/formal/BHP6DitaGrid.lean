module

public import BHP6DitaAction
public import BHP6DitaSkew

public section

noncomputable section

namespace BHP6.Dita
open Site
open Skew (Coord)

variable {K : Type} [Field K]

/-- Recover a skew array vanishing on the origin axes from its ten coordinates. -/
@[expose] def skewGrid (w : Coord → K) : Matrix Site Site K :=
  let u₁ := w .a + w .u
  let u₂ := w .a - w .u
  let v₁ := w .b + w .v
  let v₂ := w .b - w .v
  let a := w .l + w .m + w .n + w .r
  let b := w .l + w .m - w .n - w .r
  let d := w .l - w .m + w .n - w .r
  let e := w .l - w .m - w .n + w .r
  Matrix.of <| six
    (six 0 0 0 0 0 0)
    (six 0 0 u₁ (w .d) a b)
    (six 0 (-u₁) 0 (-u₂) (-v₁) (-v₂))
    (six 0 (-w .d) u₂ 0 d e)
    (six 0 (-a) v₁ (-d) 0 (w .e))
    (six 0 (-b) v₂ (-e) (-w .e) 0)

/-- Read the ten skew coordinates from the paired entries of the array. -/
@[expose] def decode (x : Matrix Site Site K) : Coord → K
  | .a => (x up s + x um s)/2
  | .b => (x vp s + x vm s)/2
  | .u => (x up s - x um s)/2
  | .v => (x vp s - x vm s)/2
  | .d => x up um
  | .e => x vp vm
  | .l => (x up vp + x up vm + x um vp + x um vm)/4
  | .m => (x up vp + x up vm - x um vp - x um vm)/4
  | .n => (x up vp - x up vm + x um vp - x um vm)/4
  | .r => (x up vp - x up vm - x um vp + x um vm)/4

/-- Reconstruct the symmetric contribution from four parameters and the imaginary part. -/
@[expose] def symGrid (h : K) (z : Fin 4 → K) : Matrix Site Site K :=
  let a := -h*(z 3 + z 2)
  let b := -h*(z 3 - z 2)
  let d := -h*(z 3 + z 1)
  let e := -h*(z 3 - z 1)
  let f := -h*(z 1 + z 2)
  let k := -h*(-z 1 + z 2)
  Matrix.of <| six
    (six 0 a 0 b d e)
    (six a 0 (-b) 0 f k)
    (six 0 (-b) 0 (-a) (-e) (-d))
    (six b 0 (-a) 0 (-k) (-f))
    (six d f (-e) (-k) 0 0)
    (six e k (-d) (-f) 0 0)

theorem grid_polar (h : ℝ) (z : Fin 4 → ℝ) (w : Coord → ℝ) :
    Polar (symGrid h z) (skewGrid w) := by
  constructor
  · intro i; cases i <;> rfl
  · intro i j; cases i <;> cases j <;> rfl
  · intro i j; cases i <;> cases j <;> simp [skewGrid, six]
  · intro i; cases i <;> rfl

theorem decode_grid (w : Coord → ℝ) : decode (skewGrid w) = w := by
  funext k
  cases k <;> simp only [decode, skewGrid, Matrix.of_apply, six] <;> ring

theorem grid_decode {p x : Vel} (h : Polar p x) : skewGrid (decode x) = x := by
  have dg (i : Site) : x i i = 0 := by linear_combination (1/2 : ℝ) * h.skew i i
  have row (i : Site) : x o i = 0 := by rw [h.skew i o, h.base, neg_zero]
  apply Matrix.ext
  intro i j
  cases i <;> cases j <;> simp only [skewGrid, decode, Matrix.of_apply, six, dg, row,
    h.base, h.skew up s, h.skew um s, h.skew vp s, h.skew vm s, h.skew up um,
    h.skew vp vm, h.skew up vp, h.skew up vm, h.skew um vp, h.skew um vm] <;> ring

end BHP6.Dita
