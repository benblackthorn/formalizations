module

public import Cyc22DigitsLabelCentralFlatJetCanvas
public import Cyc22DigitsLabelCentralFlatQuadInk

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

variable {l m : Four ℤ} {j w : ℕ}

/-- Coordinatewise complex combination of two four-entry integer words. -/
abbrev tint (s : ℂ) (l m : Four ℤ) : Four ℂ :=
  (mix s l.1 m.1,fun i => mix s (l.2 i) (m.2 i))

/-- Sum of all four entries of the integer word. -/
abbrev mass4 (l : Four ℤ) := l.1 + act zOnes l.2
/-- Integer signed sum against the four displacements from a given residue. -/
abbrev signedAt (y : Quartet) (l : Four ℤ) (x : F) :=
  intTone (y.1-x)*l.1 + act (fun i => intTone (y.2 i-x)) l.2

/-- Zero distinguished coordinate with a flat remaining triple. -/
abbrev clear4 (l : Four ℤ) := l.1 = 0 ∧ flat3 l.2
/-- Triple positions active in at least one of the two words. -/
abbrev levels4 (l m : Four ℤ) :=
  (Finset.univ : Finset (Fin 3)).filter fun i => ¬ (l.2 i = 0 ∧ m.2 i = 0)
/-- Number of positions active in the union of two word supports. -/
abbrev used4 (l m : Four ℤ) :=
  (levels4 l m).card + if l.1 = 0 ∧ m.1 = 0 then 0 else 1

theorem tint_sum (s : ℂ) (l m : Four ℤ) :
    total4 (tint s l m) = mix s (mass4 l) (mass4 m) := by
  simp only [total4,ones,mix,act,mass4,zOnes,Int.cast_add,Int.cast_mul,Int.cast_one]
  ring

theorem tint_steady (q : C22ProjectiveRoot) (d : Bool) (a : F) (l m : Four ℤ) :
    Steady4 q (tint (ink q d a) l m) :=
  ⟨ink_steady q d a _ _,fun _i => ink_steady q d a _ _⟩

theorem tint_ne (q : C22ProjectiveRoot) (d : Bool) (ha : a ≠ 0)
    (hn : ¬ (clear4 l ∧ clear4 m)) : tint (ink q d a) l m ≠ 0 := by
  intro he
  have hh := (ink_zero q d ha l.1 m.1).mp (congrArg Prod.fst he)
  have ht (i : Fin 3) := (ink_zero q d ha (l.2 i) (m.2 i)).mp (congrFun (congrArg Prod.snd he) i)
  exact hn ⟨⟨hh.1,(ht 0).1,(ht 1).1,(ht 2).1⟩,⟨hh.2,(ht 0).2,(ht 1).2,(ht 2).2⟩⟩

theorem tint_used (q : C22ProjectiveRoot) (d : Bool) (ha : a ≠ 0) (l m : Four ℤ) :
    weight4 (tint (ink q d a) l m) = used4 l m := by
  classical
  have hh : activeSlots (tint (ink q d a) l m).2 = levels4 l m := by
    ext i
    rw [slot_mem,levels4,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
    exact not_congr (ink_zero q d ha _ _)
  rw [weight4,hh,used4]
  simp only [ink_zero q d ha]

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
