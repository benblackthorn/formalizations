module

public import Mathlib.LinearAlgebra.Pi

public section

/- A cube of 2^n coordinates indexed by ordered Boolean words.
   The leading bit records occurrence of the first exterior letter.
   We use signed pairs, not an assumed exactness theorem. -/
noncomputable section
namespace Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
namespace Koszul

/-- Bit strings indexing the exterior basis, with one empty string. -/
@[expose] def Bits : ℕ → Type
  | 0 => Unit
  | n+1 => Bool × Bits n

/-- Koszul chains represented by their coefficients on bit strings. -/
abbrev Chain (R : Type*) (n : ℕ) := Bits n → R

variable {R : Type*} [CommRing R] {n : ℕ}

/-- Coefficients indexed by strings beginning with false. -/
@[expose] def lo : Chain R (n+1) →ₗ[R] Chain R n where
  toFun x i := x (false,i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coefficients indexed by strings beginning with true. -/
@[expose] def hi : Chain R (n+1) →ₗ[R] Chain R n where
  toFun x i := x (true,i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Combine two chains according to the leading bit. -/
@[expose] def pack (x y : Chain R n) : Chain R (n+1) :=
  fun p : Bool × Bits n => if p.1 = true then y p.2 else x p.2

theorem pair_ext {x y : Chain R (n+1)} (l : lo x = lo y) (h : hi x = hi y) : x = y := by
  have on_pair (p : Bool × Bits n) : x p = y p := by
    obtain ⟨b,i⟩ := p
    cases b with
    | false => exact congrFun l i
    | true => exact congrFun h i
  exact funext on_pair

/-- Linear map formed by packing the outputs of two linear maps. -/
@[expose] def join {V : Type*} [AddCommGroup V] [Module R V]
    (f g : V →ₗ[R] Chain R n) : V →ₗ[R] Chain R (n+1) where
  toFun z := pack (f z) (g z)
  map_add' a b := by
    apply pair_ext
    · exact f.map_add a b
    · exact g.map_add a b
  map_smul' c a := by
    apply pair_ext
    · exact f.map_smul c a
    · exact g.map_smul c a

/-- Sequence obtained by omitting its first entry. -/
@[expose] def tail (f : Fin (n+1) → R) (i : Fin n) := f i.succ

/-- Sum of pairwise products of the two sequences. -/
@[expose] def dot : {k : ℕ} → (Fin k → R) → (Fin k → R) → R
  | 0, _, _ => 0
  | _k+1, f, a => f 0 * a 0 + dot (tail f) (tail a)

/-- Koszul differential split according to the leading bit. -/
@[expose] def diff : {k : ℕ} → (Fin k → R) → Chain R k →ₗ[R] Chain R k
  | 0, _ => 0
  | _k+1, f =>
    let t := diff (tail f)
    join (t.comp lo + f 0 • hi) (-(t.comp hi))

/-- Exterior multiplication by the coefficient vector in the same splitting. -/
@[expose] def hom : {k : ℕ} → (Fin k → R) → Chain R k →ₗ[R] Chain R k
  | 0, _ => 0
  | _k+1, a =>
    let t := hom (tail a)
    join (t.comp lo) (a 0 • lo - t.comp hi)

theorem diff_lo (f : Fin (n+1) → R) (z : Chain R (n+1)) :
    lo (diff f z) = diff (tail f) (lo z) + f 0 • hi z := rfl

theorem diff_hi (f : Fin (n+1) → R) (z : Chain R (n+1)) :
    hi (diff f z) = -diff (tail f) (hi z) := rfl

theorem hom_lo (a : Fin (n+1) → R) (z : Chain R (n+1)) :
    lo (hom a z) = hom (tail a) (lo z) := rfl

theorem hom_hi (a : Fin (n+1) → R) (z : Chain R (n+1)) :
    hi (hom a z) = a 0 • lo z - hom (tail a) (hi z) := rfl

end Koszul
end Legendre.Kary.Signed.Laurent.FourierNewton.LabelledCircuit.Physical.Displayed.Endpoint
end
