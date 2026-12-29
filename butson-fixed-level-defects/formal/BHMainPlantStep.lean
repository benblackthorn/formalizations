module

public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.Ring

public section

noncomputable section
namespace BHMain.Plant

/-- Vectors of residues with coordinates indexed by `D`. -/
abbrev Vec (m : ℕ) (D : Type) := D → ZMod m
/-- A block label followed by its two Fourier frequency coordinates. -/
abbrev Site (m : ℕ) (D : Type) := Vec m D × ZMod m × ZMod m × Vec m D
/-- A permutation of the residue vectors for each scalar fibre. -/
abbrev Family (m : ℕ) (D : Type) := ZMod m → Equiv.Perm (Vec m D)

variable {m : ℕ} {D : Type}

/-- Origin of the vector coordinates over the residue ring. -/
@[expose] def zeroV : Vec m D := fun _ => 0
/-- Componentwise addition of displacement vectors modulo `m`. -/
@[expose] def plus (x y : Vec m D) : Vec m D := fun i => x i + y i
/-- Directed displacement from `y` to `x` modulo `m`. -/
@[expose] def diff (x y : Vec m D) : Vec m D := fun i => x i - y i
/-- Multiply each vector coordinate by the same residue. -/
@[expose] def scale (c : ZMod m) (x : Vec m D) : Vec m D := fun i => c * x i

/-- w and v denote the letter and the inverse residue. No other slot is inverted. -/
@[expose] def step (P : Family m D) (w v : ZMod m) (x : Site m D) : Site m D :=
  let s := x.1
  let j := x.2.1
  let a := x.2.2.1
  let b := x.2.2.2
  let t := (P j).symm (plus (P j s) (scale v b))
  let k := j + v * a
  (t, k, a, scale w (diff (P k t) (P k s)))

theorem read_step (P : Family m D) (w v a : ZMod m)
    {s t b : Vec m D} {j : ZMod m}
    (turn : P j t = plus (P j s) (scale v b)) :
    step P w v (s,j,a,b) =
      (t, j + v*a, a, scale w (diff (P (j+v*a) t) (P (j+v*a) s))) := by
  simp only [step, ← turn, Equiv.symm_apply_apply]

theorem opposite (P : Family m D) (w v : ZMod m) (wv : w*v=1) :
    Function.LeftInverse (step P (-w) (-v)) (step P w v) := by
  rintro ⟨s,j,a,b⟩
  let t := (P j).symm (plus (P j s) (scale v b))
  let k := j+v*a
  let c := scale w (diff (P k t) (P k s))
  have forward : P j t = plus (P j s) (scale v b) :=
    (P j).apply_symm_apply _
  have reverse : P k s = plus (P k t) (scale (-v) c) := by
    funext i
    change P k s i = P k t i + (-v) * (w * (P k t i - P k s i))
    rw [← mul_assoc, neg_mul, mul_comm v w, wv]
    ring
  have back : k + (-v)*a = j := by dsimp [k]; ring
  have last : scale (-w) (diff (P j s) (P j t)) = b := by
    rw [forward]
    funext i
    change (-w) * (P j s i - (P j s i + v * b i)) = b i
    calc
      _ = (w*v) * b i := by ring
      _ = b i := by rw [wv, one_mul]
  change step P (-w) (-v) (t,k,a,c) = (s,j,a,b)
  rw [read_step P (-w) (-v) a reverse, back, last]

/-- Frequency permutation with inverse obtained by negating the two multipliers. -/
@[expose] def letter (P : Family m D) (w v : ZMod m) (wv : w*v=1) :
    Equiv.Perm (Site m D) where
  toFun := step P w v
  invFun := step P (-w) (-v)
  left_inv := opposite P w v wv
  right_inv := by
    have back : (-w)*(-v)=1 := by rw [neg_mul_neg, wv]
    intro x
    simpa only [neg_neg] using opposite P (-w) (-v) back x

/-- Frequency permutation for a unit and its multiplicative inverse. -/
@[expose] def unitLetter (P : Family m D) (u : (ZMod m)ˣ) : Equiv.Perm (Site m D) :=
  letter P (u : ZMod m) ((u⁻¹ : (ZMod m)ˣ) : ZMod m) (by
    rcases u with ⟨w,v,wv,_⟩
    exact wv)

end BHMain.Plant
end
