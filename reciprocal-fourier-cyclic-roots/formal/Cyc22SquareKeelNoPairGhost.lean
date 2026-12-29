module

public import Cyc22SquareKeelFreePair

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

theorem charge_active {q : ℂ} (hq : IsPrimitiveRoot q 22)
    {E Y N : Finset Key} {i j : Key} {Z : FiveSlots}
    (ij : i≠j) (fi : i∉E) (fj : j∉E) (ab : Z.i≠Z.j)
    {d v : Key → ℂ} (n : Harbor.active (insert i (insert j E)) Y d v)
    (k : ∀ z∈Z.keys,charge q (insert i (insert j E)) Y N d v z=0) :
    Harbor.active E Y d v := by
  by_contra no
  have d0 : ∀ t∈E,d t=0 :=
    fun t ht => by by_contra nk; exact no (Or.inl ⟨t,ht,nk⟩)
  have v0 : ∀ t∈Y,v t=0 :=
    fun t ht => by by_contra nk; exact no (Or.inr ⟨t,ht,nk⟩)
  have atz : ∀ z∈Z.keys,d i*another q i z+d j*another q j z=0 := by
    intro z hz
    have h := k z hz
    have dz : (∑ t∈E,d t*W q (-z*t))=0 :=
      Finset.sum_eq_zero fun t ht => by rw [d0 t ht,zero_mul]
    have vz : (∑ t∈Y,v t*burst (W q) N t z)=0 :=
      Finset.sum_eq_zero fun t ht => by rw [v0 t ht,zero_mul]
    rw [free_charge q ij fi fj,charge,dz,vz,zero_add,add_zero] at h
    exact h
  have e := wave_pivot hq ij ab
  have zw : wheel (another q i) (another q j) Z.i Z.j=0 := by
    unfold wheel
    apply wheel_kernel.mpr
    refine ⟨d i,d j,?_,atz _ (by simp [FiveSlots.keys]),atz _ (by simp [FiveSlots.keys])⟩
    rcases n with ⟨t,ht,h⟩|⟨t,ht,h⟩
    · simp only [Finset.mem_insert] at ht
      rcases ht with rfl|rfl|k0
      · exact .inl h
      · exact .inr h
      · exact (h (d0 t k0)).elim
    · exact (h (v0 t ht)).elim
  exact e zw

end Basin

end Keel

end Regular

end Grading

end Cyc22.Rect
