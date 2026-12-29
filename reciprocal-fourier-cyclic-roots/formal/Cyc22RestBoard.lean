module

public import Cyc22RestLayout

/-! Signed rows and the eight selected coordinates, with the last quadratic free. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
open Seed
open IntegralJet
open Polynomial

attribute [local instance] primeFact

/-- Tagged site in either the bright or the shadow set. -/
inductive Shot (a b : F)
| light (z : F) (h : z ∈ bright a b)
| dark (z : F) (h : z ∈ shadow a b)

variable {a b : F} {U V : Keys}

/-- Residue underlying a tagged site of either kind. -/
@[expose] def Shot.site : Shot a b → F
  | .light z _ => z
  | .dark z _ => z

/-- Integer sign distinguishing the bright and shadow tags. -/
@[expose] def Shot.side : Shot a b → ℤ
  | .light _ _ => 1
  | .dark _ _ => -1

/-- Eight values indexed in the order supplied. -/
@[expose] def oct {R : Type} (x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : R) (i : Fin 8) : R :=
  match i.val with
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂
  | 3 => x₃
  | 4 => x₄
  | 5 => x₅
  | 6 => x₆
  | _ => x₇

theorem oct_sum {R : Type} [AddCommMonoid R] (f : Fin 8 → R) :
    (∑ i, f i) = f 0+(f 1+(f 2+(f 3+(f 4+(f 5+(f 6+f 7)))))) := by
  simp [Fin.sum_univ_succ]

/-- Ordered list of eight tagged sites for the two key sets. -/
@[expose] def select8 (a b : F) : Fin 8 → Shot a b :=
  oct (R := Shot a b) (.light a (by simp [bright])) (.light b (by simp [bright]))
    (.light 1 (by simp [bright, pole])) (.light 2 (by simp [bright, pole]))
    (.light (-3) (by simp [bright, pole])) (.dark a (by simp [shadow]))
    (.dark b (by simp [shadow])) (.dark (-1) (by simp [shadow, anti_iff, pole]))

/-- Evaluation board assembled from eight rows at each tagged site. -/
@[expose] noncomputable def board (u : IntegralDual U) (v : IntegralDual V)
    (a b : F) : Table (Fin 8) (Shot a b) where
  body s := oct (row u 0 s.site) (row u 1 s.site) (row u 2 s.site)
    (row u 3 s.site) (row u 4 s.site) (row u 5 s.site)
    (C (-5*s.side) * row v 0 s.site) (C (-5*s.side) * row v 1 s.site)
  high s := C (-5*s.side) * row v 2 s.site

/-- Eight polynomial weights multiplied by the corresponding row scales. -/
@[expose] def rescaled (u : IntegralDual U) (v : IntegralDual V)
    (w : Fin 8 → F) : Fin 8 → F :=
  oct (scale u 0*w 0) (scale u 1*w 1) (scale u 2*w 2)
    (scale u 3*w 3) (scale u 4*w 4) (scale u 5*w 5)
    (scale v 0*w 6) (scale v 1*w 7)

/-- Polynomial through degree five from the first six weights. -/
@[expose] def wide (w : Fin 8 → F) (t : F) : F :=
  w 0 + w 1*t + w 2*t^2 + w 3*t^3 + w 4*t^4 + w 5*t^5

/-- Affine polynomial from the last two weights. -/
@[expose] def narrow (w : Fin 8 → F) (t : F) : F := w 7*t+w 6

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble.Top
