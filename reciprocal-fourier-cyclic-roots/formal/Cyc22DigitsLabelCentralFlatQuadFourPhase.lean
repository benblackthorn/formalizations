module

public import Cyc22DigitsLabelCentralFlatQuadDouble

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (sign scale gauss_eval)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable {q : C22ProjectiveRoot} {h r v a : F} {d : Bool} {T Y D : Keys}
  {y t : Quartet} {z : Four ℂ} {A B : Signal}

variable {u k : F} {τ : ℂ} {b c : Bool} {U V : Shore} {N : Keys}

/-- Complex embedding of a four-entry integer word. -/
abbrev lift4 (l : Four ℤ) : Four ℂ := ((l.1 : ℂ),embed3 l.2)

theorem lift_steady (q : C22ProjectiveRoot) (l : Four ℤ) :
    Steady4 q (lift4 l) := ⟨constant_steady q _,fun _ => constant_steady q _⟩

theorem phase_four (hy : Separated y) (hv : v ≠ 0) (hs : Steady4 q z)
    (hz : wave4 q y z v = 0) : z = 0 := by
  by_contra hn
  have he : train4 q 0 y z v = 0 := by rw [train4,sub_zero,hz]
  exact hv ((train4_zero hy hn hs 0 v).mp he).2

theorem cast_vol (A B C : Vec ℤ) :
    ((br A B C : ℤ) : ℂ) = br (embed3 A) (embed3 B) (embed3 C) := by
  simp only [br,embed3,Int.cast_add,Int.cast_sub,Int.cast_mul]

/-- Vanishing of the indexed combination of four columns with word coefficients. -/
abbrev vanishes4 (D A B C : Vec ℂ) (z : Four ℂ) :=
  ∀ i, z.1*D i + z.2 0*A i + z.2 1*B i + z.2 2*C i = 0

theorem first_pivot (D A B C : Vec ℂ) (w x y z : ℂ)
    (h : ∀ i, w*D i + x*A i + y*B i + z*C i = 0) :
    br A B C*x = w*(-br D B C) := by
  have hv : (fun i => w*D i + x*A i + y*B i + z*C i) = (0 : Vec ℂ) :=
    funext h
  calc
    _ = br (fun i => w*D i + x*A i + y*B i + z*C i) B C - w*br D B C := by
      unfold br
      ring
    _ = _ := by rw [hv,mul_neg]; simp [br]

/-- Four signed three-column brackets forming a cofactor word. -/
abbrev volumeWord (D A B C : Vec ℤ) : Four ℤ :=
  (br A B C,![-br D B C,-br D C A,-br D A B])

theorem pivot_values (D A B C : Vec ℤ)
    (he : vanishes4 (embed3 D) (embed3 A) (embed3 B) (embed3 C) z) (i : Fin 3) :
    ((br A B C : ℤ) : ℂ)*z.2 i = z.1*(lift4 (volumeWord D A B C)).2 i := by
  have h₁ := first_pivot (embed3 D) (embed3 B) (embed3 C) (embed3 A)
    z.1 (z.2 1) (z.2 2) (z.2 0) (fun j => by rw [← he j]; ring)
  have h₂ := first_pivot (embed3 D) (embed3 C) (embed3 A) (embed3 B)
    z.1 (z.2 2) (z.2 0) (z.2 1) (fun j => by rw [← he j]; ring)
  rw [br_rotate (embed3 A) (embed3 B) (embed3 C)] at h₁
  rw [← br_rotate (embed3 C) (embed3 A) (embed3 B)] at h₂
  fin_cases i
  · change ((br A B C : ℤ) : ℂ)*z.2 0 = z.1*((-br D B C : ℤ) : ℂ)
    rw [Int.cast_neg,cast_vol,cast_vol]
    exact first_pivot _ _ _ _ _ _ _ _ he
  · change ((br A B C : ℤ) : ℂ)*z.2 1 = z.1*((-br D C A : ℤ) : ℂ)
    rw [Int.cast_neg,cast_vol,cast_vol]
    exact h₁
  change ((br A B C : ℤ) : ℂ)*z.2 2 = z.1*((-br D A B : ℤ) : ℂ)
  rw [Int.cast_neg,cast_vol,cast_vol]
  exact h₂

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
