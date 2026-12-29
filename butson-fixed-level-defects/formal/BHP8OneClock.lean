module

public import BHP8SixMoment
public import BHClockPlacement
public import BHC5BalanceTensor
public import BHC5LiteralClock
public import BHC5OrdinaryTrace
public import Mathlib.Data.ZMod.Units

import BHClockPlacementReduce
import BHC5RawUnitBalance

public section

/- One clock after the entire ordinary word. The same physical unit
   is reduced modulo eight on the seed letters, never on the clock. -/
noncomputable section

namespace Butson.EightMoment
open Butson.ClockPlacement (attachClock outside_letter)
open Butson.SheetMeasure
open Butson.FourierLetter (tone)
open Butson.TensorScale.Literal.Bridge (letters)

/-- Tensor index with a single additional residue for the Fourier factor. -/
abbrev Extended (q r : ℕ) := Axis r × ZMod q
/-- Seed-cell word and one Fourier cell, with row and column residues grouped. -/
abbrev Site (q r : ℕ) := (Fin r → Cell) × (ZMod q × ZMod q)

variable {q : ℕ} [NeZero q]

/-- Ordinary tensor power followed by a single Fourier factor. -/
@[expose] def clock (q : ℕ) (r : ℕ) : Matrix (Extended q r) (Extended q r) ℂ :=
  attachClock q (root q) (bare r)

theorem clock_order (r : ℕ) : Fintype.card (Extended q r) = 6^r*q := by
  simp only [Extended,Axis,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card]

theorem clock_gram (q : ℕ) [NeZero q] (r : ℕ) : Physical.Balanced (clock q r) := by
  have f := Physical.raw_balanced (primitive q) (1 : (ZMod q)ˣ)
  rw [Partial.raw_one (primitive q)] at f
  exact Physical.balanced_pair (bare_gram r) f

theorem clock_level (h : 8 ∣ q) (r : ℕ) (x y : Extended q r) :
    clock q r x y ^ q = 1 := by
  have e (i j : Fin 6) : H i j ^ q = 1 := by
    obtain ⟨k,hk⟩ := h
    rw [hk,pow_mul,at_level i j,one_pow]
  have w : (∏ n, H (x.1 n) (y.1 n)) ^ q = 1 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one (fun n _ => e _ _)
  change ((∏ n, H (x.1 n) (y.1 n)) * root q ^ (x.2*y.2).val) ^ q = 1
  rw [mul_pow,w,one_mul,← pow_mul,Nat.mul_comm (x.2*y.2).val q,pow_mul,
    (primitive q).pow_eq_one,one_pow]

/-- Reorder row and column indices into the seed-cell word and Fourier cell. -/
def packSites (q r : ℕ) : Extended q r × Extended q r ≃ Site q r where
  toFun p := (fun n => (p.1.1 n,p.2.1 n),p.1.2,p.2.2)
  invFun z := ((fun n => (z.1 n).1,z.2.1),(fun n => (z.1 n).2,z.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Twisted Berezin operator for the Fourier factor alone. -/
@[expose] def dial (s : (ZMod q)ˣ) : Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ :=
  Matrix.of fun x y => (q : ℂ)⁻¹ * tone (root q) (s.val*(x.1-y.1)*(y.2-x.2))

/-- Tensor the common seed twist with the matching Fourier twist. -/
@[expose] def coupled (h : 8 ∣ q) (r : ℕ) (s : (ZMod q)ˣ) :
    Matrix (Site q r) (Site q r) ℂ :=
  Matrix.of fun x y =>
    Moments.tensor r (B (ZMod.unitsMap h s)) x.1 y.1 * dial s x.2 y.2

theorem ordered (h : 8 ∣ q) (r : ℕ) (s : (ZMod q)ˣ)
    (x y : Extended q r × Extended q r) :
    letters q (clock q r) s x y = coupled h r s (packSites q r x) (packSites q r y) :=
  outside_letter (primitive q) h s H at_level r x.1.1 x.2.1 y.1.1 y.2.1
    x.1.2 x.2.2 y.1.2 y.2.2

end Butson.EightMoment
