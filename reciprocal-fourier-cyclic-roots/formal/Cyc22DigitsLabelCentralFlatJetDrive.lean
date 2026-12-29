module

public import Cyc22DigitsLabelCentralFlatJetIndependent
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open C22Digits.Center (sign scale gauss_eval)

/-- Constant three-entry vector with complex value one. -/
abbrev ones : Vec ℂ := fun _ => 1
/-- Three character signs at displacements from the specified residue. -/
abbrev point (y : Labels) (x : F) : Vec ℂ := fun i => sign (y i - x)

/-- Each physical minority coefficient absorbs its own center phase. -/
abbrev placed (q : C22ProjectiveRoot) (h : F) (y : Labels) (B : Signal) : Vec ℂ :=
  fun i => capWave q (h*y i) * B (y i)

/-- Wave action on the coefficient triple at translated frequencies. -/
abbrev train (q : C22ProjectiveRoot) (h : F) (y : Labels) (b : Vec ℂ) : Signal :=
  fun r => act (wave q y (r-h)) b

/-- h is the character center. The exceptional frequency v
need not equal h, even when the marked word has only one hole. -/
@[expose] def drive (a h v : F) (τ : ℂ) (M : Signal) (r : F) : ℂ :=
  sign a * sign (r-h) * M r + if r = v then τ else 0

/-- Scaled signed point action with an additional wave term. -/
abbrev beacon (q : C22ProjectiveRoot) (a h v : F) (τ : ℂ)
    (y : Labels) (b : Vec ℂ) (x : F) :=
  scale q a * act (point y x) b + τ * capWave q ((h-v)*x)

variable (q : C22ProjectiveRoot) (h : F) (y : Labels)

theorem placed_ne {B : Signal} (hn : weightsAt B y ≠ 0) : placed q h y B ≠ 0 := by
  intro hz
  apply hn
  funext i
  have he : capWave q (h*y i) * B (y i) = 0 := congrFun hz i
  exact (mul_eq_zero.mp he).resolve_left (capWave_ne q _)

theorem placed_train {B : Signal} (hy : Clean y) (hw : Within (Sites y) B) :
    train q h y (placed q h y B) = ft q B := by
  funext r
  rw [← triple_ft q hy hw]
  have hp (i : Fin 3) :
      capWave q ((r-h)*y i) * (capWave q (h*y i)*B (y i)) =
      capWave q (r*y i) * B (y i) := by
    rw [← mul_assoc,← capWave_add,show (r-h)*y i + h*y i = r*y i by ring]
  simp only [train,act,wave,placed,weightsAt,hp]

theorem train_center (b : Vec ℂ) : train q h y b h = act ones b := by
  simp only [train,act,wave,ones,sub_self,zero_mul,capWave_zero]

theorem train_sum (b : Vec ℂ) (x : F) (p : Signal) :
    (∑ r, p (r-h) * train q h y b r * capWave q ((h-r)*x)) =
      act (fun i => ∑ t, p t * capWave q (t*(y i-x))) b := by
  have he (i : Fin 3) :
      (∑ r, p (r-h) * (wave q y (r-h) i * b i) * capWave q ((h-r)*x)) =
      (∑ t, p t * capWave q (t*(y i-x))) * b i := by
    rw [← shifted_sum q h x (y i) p,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by unfold wave; ring
  simp only [train,act,mul_add,add_mul,Finset.sum_add_distrib,he]

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
