module

public import Cyc22BalancedChart
public import Cyc22BalancedShiftSeed
import Cyc22BalancedCommon

/-!
# Distinct row triples and two ordered, centered frequency sets
-/

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
  renaming mount → band

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

open SevenOne.Balanced

/-- X,Y omit the common site. Neither the relative center of X,Y nor
any containment of the two column sets is stipulated. -/
structure Panel where
  /-- First nonzero triple in the disjoint row decomposition. -/
  X : Finset F
  /-- Second nonzero triple in the disjoint row decomposition. -/
  Y : Finset F
  /-- Six column sites with vanishing sum in panel coordinates. -/
  C : Finset F
  /-- Three column sites in the shorter panel layer. -/
  D : Finset F
  nx : X.card = 3
  ny : Y.card = 3
  ex : (0:F) ∉ X
  ey : (0:F) ∉ Y
  sep : Disjoint X Y
  nc : C.card = 6
  nd : D.card = 3
  center : ∑ d ∈ C, d = 0

/-- Cyclic cut with the common site restored and signed row weights. -/
@[expose] def Panel.cut (P : Panel) : Cut :=
  ⟨insert 0 (P.X ∪ P.Y), P.C, P.D, fun x =>
    if x ∈ P.X then 1 else if x ∈ P.Y then -1 else 0⟩

/-- Source masks and both inverse changes of coordinates remain named. -/
structure Labels (U V : Shore) (P : Panel) (y k z : F) (ε : Fin 2) : Prop where
  even : keys U 0 = band y k (insert 0 P.X)
  odd : keys U 1 = band y k (insert 0 P.Y)
  large : largeKeys V ε = band z k⁻¹ P.C
  small : smallKeys V ε = band z k⁻¹ P.D

variable {q : C22ProjectiveRoot} {U V : Shore}

/-- Mean of the large column layer. -/
@[expose] noncomputable def Chart.z (h : Chart q U V) : F := sixMean (largeKeys V h.ε)

/-- Panel obtained by centering both row layers and inversely scaling the columns. -/
@[expose] noncomputable def Chart.panel (h : Chart q U V) (k : F) (hk : k ≠ 0) :
    Panel where
  X := (pull h.y k (keys U 0)).erase 0
  Y := (pull h.y k (keys U 1)).erase 0
  C := pull h.z k⁻¹ (largeKeys V h.ε)
  D := pull h.z k⁻¹ (smallKeys V h.ε)
  nx := by
    have h0 : 0 ∈ pull h.y k (keys U 0) := by simpa [pull_mem] using h.both.1
    rw [Finset.card_erase_of_mem h0, pull_card h.y hk, h.even]
  ny := by
    have h0 : 0 ∈ pull h.y k (keys U 1) := by simpa [pull_mem] using h.both.2
    rw [Finset.card_erase_of_mem h0, pull_card h.y hk, h.odd]
  ex := Finset.notMem_erase _ _
  ey := Finset.notMem_erase _ _
  sep := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨hn,he⟩ := Finset.mem_erase.mp hx
    have ho := (Finset.mem_erase.mp hy).2
    have hh : h.y+k*x ∈ keys U 0 ∩ keys U 1 :=
      Finset.mem_inter.mpr ⟨pull_mem.mp he,pull_mem.mp ho⟩
    rw [h.common,Finset.mem_singleton] at hh
    apply hn
    exact (mul_eq_zero.mp (add_left_cancel (show h.y+k*x = h.y+0 by
      rw [add_zero]; exact hh))).resolve_left hk
  nc := (pull_card _ (inv_ne_zero hk) _).trans h.large
  nd := (pull_card _ (inv_ne_zero hk) _).trans h.small
  center := long_sum h.large (inv_ne_zero hk)

theorem Chart.labels (h : Chart q U V) {k : F} (hk : k ≠ 0) :
    Labels U V (h.panel k hk) h.y k h.z h.ε := by
  constructor
  · change keys U 0 = band h.y k (insert 0 ((pull h.y k (keys U 0)).erase 0))
    have h0 : 0 ∈ pull h.y k (keys U 0) := by simpa [pull_mem] using h.both.1
    rw [Finset.insert_erase h0, restore h.y hk]
  · change keys U 1 = band h.y k (insert 0 ((pull h.y k (keys U 1)).erase 0))
    have h0 : 0 ∈ pull h.y k (keys U 1) := by simpa [pull_mem] using h.both.2
    rw [Finset.insert_erase h0, restore h.y hk]
  · exact (restore h.z (inv_ne_zero hk) _).symm
  · exact (restore h.z (inv_ne_zero hk) _).symm

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.CyclicLift
end
