module

public import BHP8ExternalCover
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.Algebra.Group.Fin.Basic

public section

/- Fin clocks used by the integration receiver. Only the inverse
   unit's actual val is needed from the generating elements. -/
noncomputable section
namespace Butson.EightMoment.Rotation.Circles.Sync.External
open scoped Fin.NatCast
variable {q : ℕ} [NeZero q]

/-- Represent a residue by its least nonnegative index below `q`. -/
def asFin : ZMod q ≃ Fin q where
  toFun x := ⟨x.val,ZMod.val_lt x⟩
  invFun i := (i.val : ZMod q)
  left_inv x := ZMod.natCast_zmod_val x
  right_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)

theorem asFin_val (x : ZMod q) : (asFin x).val = x.val := by rfl

theorem asFin_nat (n : ℕ) : asFin (n : ZMod q) = (n : Fin q) :=
  Fin.ext ((ZMod.val_natCast q n).trans (Fin.val_natCast n q).symm)

theorem asFin_zero : asFin (0 : ZMod q) = (0 : Fin q) := by
  simpa only [Nat.cast_zero] using (asFin_nat (q := q) 0)

theorem asFin_add (x y : ZMod q) : asFin (x+y) = asFin x + asFin y := by
  have p (n m : ℕ) : asFin ((n : ZMod q)+(m : ZMod q)) =
      asFin (n : ZMod q) + asFin (m : ZMod q) := by
    rw [← Nat.cast_add,asFin_nat,asFin_nat,asFin_nat,Nat.cast_add]
  simpa only [ZMod.natCast_zmod_val] using p x.val y.val

/-- Two motions and a finite index recording the Fourier exponent. -/
abbrev Target (q : ℕ) := Move × Move × Fin q

/-- Generation and closure conditions for two motions with the finite exponent in index form. -/
structure FinStarts (h : 8 ∣ q) (R : Set (Target q)) : Prop where
  /-- The neutral motions occur with exponent zero. -/
  one : (id,id,0) ∈ R
  /-- Componentwise composition adds the finite exponents. -/
  mul : ∀ {x y f g : Move} {i j : Fin q}, (x,y,i) ∈ R → (f,g,j) ∈ R →
    (x ∘ f,y ∘ g,i+j) ∈ R
  /-- Taking both inverse motions is allowed at the opposite exponent. -/
  inv : ∀ {x y : Move} {i : Fin q}, (x,y,i) ∈ R → ∀ f g : Move,
    f ∘ x = id → x ∘ f = id → g ∘ y = id → y ∘ g = id →
    ∃ j : Fin q, i+j = 0 ∧ (f,g,j) ∈ R
  /-- Pairs realized at exponent zero form a closed set. -/
  zero_closed : IsClosed {p : Move × Move | (p.1,p.2,0) ∈ R}
  /-- Prescribed unit lifts realize the generating motions at the inverse exponents. -/
  start : ∀ (i : Bool) (w : (ZMod q)ˣ), ZMod.unitsMap h w = letter i →
    ∃ j : Fin q, j.val = (↑(w⁻¹) : ZMod q).val ∧ (firstMove i,secondMove i,j) ∈ R

/-- Pull the set of indexed motions back to residue-valued exponents. -/
def pre (R : Set (Target q)) : Set (Wide q) := {x | (x.1,x.2.1,asFin x.2.2) ∈ R}

variable {h : 8 ∣ q} {R : Set (Target q)}

theorem to_wide (p : FinStarts h R) : Starts h (pre R) := by
  refine ⟨?_,?_⟩
  · constructor
    · change (id,id,asFin (0 : ZMod q)) ∈ R
      rw [asFin_zero]
      exact p.one
    · intro x y f g i j a b
      change (x ∘ f,y ∘ g,asFin (i+j)) ∈ R
      rw [asFin_add]
      exact p.mul (x := x) (y := y) (f := f) (g := g) (i := asFin i) (j := asFin j) a b
    · intro x y i a f g l r s t
      obtain ⟨j,hj,m⟩ := p.inv (i := asFin i) (x := x) (y := y) a f g l r s t
      obtain ⟨k,rfl⟩ := asFin.surjective j
      have cancel : i+k = 0 := asFin.injective (by rw [asFin_add,asFin_zero,hj])
      have eq : k = -i := add_left_cancel (cancel.trans (add_neg_cancel i).symm)
      rw [eq] at m
      exact m
    · change IsClosed {z : Move × Move | (z.1,z.2,asFin (0 : ZMod q)) ∈ R}
      rw [asFin_zero]
      exact p.zero_closed
  · intro i w a
    obtain ⟨j,e,m⟩ := p.start i w a
    have eq : j = asFin (↑(w⁻¹) : ZMod q) := Fin.ext e
    rw [eq] at m
    exact m

theorem cover_fin (p : FinStarts h R) {X Y : Move} (f : Direct (-2/3) (-1/5) X)
    (g : Direct 0 (1/3) Y) (k : Fin q) : (X,Y,k) ∈ R := by
  obtain ⟨i,rfl⟩ := asFin.surjective k
  exact cover (to_wide p) f g i

end Butson.EightMoment.Rotation.Circles.Sync.External
