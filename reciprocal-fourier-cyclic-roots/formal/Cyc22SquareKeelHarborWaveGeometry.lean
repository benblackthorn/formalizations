module

public import Cyc22SquareParadeSpread
public import Cyc22Shared93PacketVocabulary
public import Cyc22SquareCarrierWaveGeometry
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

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

namespace Panel.Parade

open Beacon

namespace Hub.InColors.Gallery.Harbor

/-- At least one nonzero weight on the two selected layers. -/
@[expose] def active (X Y : Finset Key) (u v : Key → ℂ) : Prop :=
  (∃ x∈X,u x≠0) ∨ (∃ y∈Y,v y≠0)

/-- Both column-bit equations survive at a shared key. -/
@[expose] def opposed (q : ℂ) (X Y M N : Finset Key) (u v : Key → ℂ) : Prop :=
  (∀ t∈M,packet q X u t + packet q Y v t=0) ∧
  (∀ t∈N,packet q X u t - packet q Y v t=0)

/-- Existence of active weights satisfying the opposed transform conditions. -/
@[expose] def dependent (q : ℂ) (X Y M N : Finset Key) : Prop :=
  ∃ u v,active X Y u v ∧ opposed q X Y M N u v

theorem at_original {U : Shore} {l : Bool} {X Y : Finset Key}
    (lo : presents U l X Y) {u v : Key → ℂ} (a : active X Y u v) :
    ∃ y∈U,bundle l false X Y u v y≠0 := by
  rcases a with ⟨x,h,n⟩|⟨y,h,n⟩
  · refine ⟨label l x,(lo.zero x).mpr h,?_⟩
    rw [bundle,draw_here _ h,draw_reverse,mul_zero,add_zero]
    exact n
  · refine ⟨label (!l) y,(lo.one y).mpr h,?_⟩
    rw [bundle,draw_away,draw_here _ h,zero_add]
    simpa [factorBit] using n

theorem at_column {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {U : Shore} {l : Bool} {X Y : Finset Key}
    (lo : presents U l X Y) (k : Bool) (u v : Key → ℂ) (t : Key) :
    (∑ i : ↥U,bundle l false X Y u v i.val*addr q i.val (label k t)) =
      factorBit l k*(packet q X u t + factorBit true k*packet q Y v t) := by
  rw [split_bundle lo false u v (fun i => addr q i (label k t)),
    right_wave hq,right_wave hq]
  cases l <;> cases k <;> simp [factorBit]; ring

theorem columns_zero {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {U V : Shore} {l : Bool} {X Y M N : Finset Key}
    (lo : presents U l X Y) (hi : presents V false M N)
    {u v : Key → ℂ} (a : opposed q X Y M N u v) (j : ↥V) :
    (∑ i∈U,bundle l false X Y u v i*addr q i j.val)=0 := by
  rw [← site_sum U (fun i => bundle l false X Y u v i*addr q i j.val)]
  rcases Over.display hi j.property with ⟨t,m,e⟩|⟨t,n,e⟩
  · rw [← e,at_column hq lo]
    simp [factorBit,a.1 t m]
  · rw [← e,at_column hq lo]
    have b := a.2 t n
    rw [sub_eq_add_neg] at b
    simp [factorBit,b]

/-- Weighted sum of a function at products with a given residue. -/
@[expose] noncomputable def tune (F : Key → ℂ) (X : Finset Key) (u : Key → ℂ) (t : Key) :=
  ∑ x∈X,u x * F (x*t)

/-- Sum and difference equations on the two selected frequency layers. -/
@[expose] def signs (F : Key → ℂ) (X Y M N : Finset Key) (u v : Key → ℂ) : Prop :=
  (∀ t∈M,tune F X u t+tune F Y v t=0) ∧
  (∀ t∈N,tune F X u t-tune F Y v t=0)

/-- Existence of active coefficients satisfying the signed transform equations. -/
@[expose] def kernel (F : Key → ℂ) (X Y M N : Finset Key) : Prop :=
  ∃ u v,active X Y u v ∧ signs F X Y M N u v

theorem same_packet (q : ℂ) (X : Finset Key) (u : Key → ℂ) (t : Key) :
    packet q X u t=tune (W q) X u t := by
  simp [packet,tune,mul_comm]

end Hub.InColors.Gallery.Harbor

end Panel.Parade

end Singleton

end Regular

end Grading

end Cyc22.Rect
