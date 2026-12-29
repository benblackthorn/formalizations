module

public import Cyc22SquareKeelRecoverNine

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

namespace Keel

open Cyc22.Eleven.Fixture.Transport

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Basin

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Pair
open Hub.InColors.Gallery

/-- Input values retained on the selected keys and zero elsewhere. -/
@[expose] noncomputable def retain := @Cyc22.Rect.pad

/-- The d column is present only at an original vacancy. At a shared
key the vanishing condition below is compulsory, so retaining all of N
rather than only N \\ M makes exactly the same signed contribution. -/
@[expose] noncomputable def assign (H N : Finset Key) (d B : Key → ℂ) (t : Key) :=
  retain H d t + retain N (fun u => 2*B u) t - B t

theorem recover_value {M N : Finset Key} {A B : Key → ℂ}
    (a : ∀ t∈M,A t+B t=0) (b : ∀ t∈N,A t-B t=0) :
    A=assign (M∪N)ᶜ N (fun t => A t+B t) B := by
  funext t
  by_cases n : t∈N
  · have h : t∉(M∪N)ᶜ := by simp [n]
    simp only [assign,retain,Cyc22.Rect.pad,ite_eq_right h,ite_eq_left n]
    linear_combination b t n
  · by_cases m : t∈M
    · have h : t∉(M∪N)ᶜ := by simp [m]
      simp only [assign,retain,Cyc22.Rect.pad,ite_eq_right h,ite_eq_right n]
      linear_combination a t m
    · have h : t∈(M∪N)ᶜ := by simp [m,n]
      simp only [assign,retain,Cyc22.Rect.pad,ite_eq_left h,ite_eq_right n]
      ring

theorem assign_signs {M N : Finset Key} {B : Key → ℂ} (d : Key → ℂ)
    (v : ∀ t∈M∩N,B t=0) :
    (∀ t∈M,assign (M∪N)ᶜ N d B t+B t=0) ∧
    (∀ t∈N,assign (M∪N)ᶜ N d B t-B t=0) := by
  constructor
  · intro t m
    by_cases n : t∈N
    · simp [assign,retain,Cyc22.Rect.pad,m,n,v t (Finset.mem_inter.mpr ⟨m,n⟩)]
    · simp [assign,retain,Cyc22.Rect.pad,m,n]
  · intro t n
    simp [assign,retain,Cyc22.Rect.pad,n]; ring

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
