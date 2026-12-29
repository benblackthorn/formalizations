module

public import Cyc22SquareTenCollinear
public import Cyc22SquareTenHoles
public import Mathlib.Data.Finset.Card

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.CentralFold
  renaming CoeffRow → Signs

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Decade
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound
namespace Residue

variable {q : ℂ} {w : Frame.MapKey} {σ : Signs} {H Y : Finset Z}

/-- Vanishing of signed power moments of orders one, two and three. -/
@[expose] def Vanish3 (σ : Signs) : Prop :=
  digit σ 1 = 0 ∧ digit σ 2 = 0 ∧ digit σ 3 = 0

/-- Three multiplicative relations among the first five signed moments. -/
@[expose] def Chain (σ : Signs) : Prop :=
  digit σ 1 * digit σ 3 = digit σ 2 * digit σ 2 ∧
  digit σ 1 * digit σ 4 = digit σ 2 * digit σ 3 ∧
  digit σ 1 * digit σ 5 = digit σ 3 * digit σ 3

theorem Flat.moments (test : Flat q w σ H Y) (hq : IsPrimitiveRoot q 22)
    (size : H.card=3) (len : Y.card=2) : Vanish3 σ := by
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := Finset.card_eq_three.mp size
  obtain ⟨y,z,yz,rfl⟩ := Finset.card_eq_two.mp len
  have ha : a ∈ ({a,b,c} : Finset Z) := by simp
  have hb : b ∈ ({a,b,c} : Finset Z) := by simp
  have hc : c ∈ ({a,b,c} : Finset Z) := by simp
  have hy : y ∈ ({y,z} : Finset Z) := by simp
  have hz : z ∈ ({y,z} : Finset Z) := by simp
  have n := wing1_ne ab.symm
  have m := wing2_ne ab.symm ac.symm bc.symm
  have h0 := single_zero (i := 1) (r := 0)
      hq (test.single (.edge ha hb) (.point hy))
      (tune1 hq w a b) (tune0 hq w y) n one_ne_zero (by decide)
  have h1 := single_zero (i := 2) (r := 0)
       hq (test.single (second ha hb hc) (.point hy))
      (tune2 hq w a b c) (tune0 hq w y) m one_ne_zero (by decide)
  have h2 := single_zero (i := 2) (r := 1)
       hq (test.single (second ha hb hc) (Diff.edge hy hz).arm)
      (tune2 hq w a b c) (tune1 hq w y z) m (wing1_ne yz.symm) (by decide)
  exact ⟨h0,h1,h2⟩

theorem Line.moments (test : Line q w σ H Y) (hq : IsPrimitiveRoot q 22)
    (size : H.card=4) (len : Y.card=3) : Chain σ := by
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩ := Finset.card_eq_four.mp size
  obtain ⟨y,z,t,yz,yt,zt,rfl⟩ := Finset.card_eq_three.mp len
  have ha : a ∈ ({a,b,c,d} : Finset Z) := by simp
  have hb : b ∈ ({a,b,c,d} : Finset Z) := by simp
  have hc : c ∈ ({a,b,c,d} : Finset Z) := by simp
  have hd : d ∈ ({a,b,c,d} : Finset Z) := by simp
  have hy : y ∈ ({y,z,t} : Finset Z) := by simp
  have hz : z ∈ ({y,z,t} : Finset Z) := by simp
  have ht : t ∈ ({y,z,t} : Finset Z) := by simp
  have n := wing1_ne ab.symm
  have m := wing2_ne ab.symm ac.symm bc.symm
  have l := wing3_ne ab.symm ac.symm bc.symm ad.symm bd.symm cd.symm
  have p := wing1_ne yz.symm
  have r := wing2_ne yz.symm yt.symm zt.symm
  have h0 := square_zero (i := 1) (j := 2) (r := 0) (s := 1)
      hq (test.square (.edge ha hb) (second ha hb hc)
        (.point hy) (Diff.edge hy hz).arm)
      (tune1 hq w a b) (tune2 hq w a b c) (tune0 hq w y) (tune1 hq w y z)
      n m one_ne_zero p (by decide)
  have h1 := square_zero (i := 1) (j := 3) (r := 0) (s := 1)
       hq (test.square (.edge ha hb) (third ha hb hc hd)
        (.point hy) (Diff.edge hy hz).arm)
      (tune1 hq w a b) (tune3 hq w a b c d) (tune0 hq w y) (tune1 hq w y z)
      n l one_ne_zero p (by decide)
  have h2 := square_zero (i := 1) (j := 3) (r := 0) (s := 2)
       hq (test.square (.edge ha hb) (third ha hb hc hd)
        (.point hy) (second hy hz ht).arm)
      (tune1 hq w a b) (tune3 hq w a b c d) (tune0 hq w y) (tune2 hq w y z t)
      n l one_ne_zero r (by decide)
  exact ⟨h0,h1,h2⟩

end Residue

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
